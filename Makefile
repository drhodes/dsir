EXE=.lake/build/bin/minimal
AS=riscv64-linux-gnu-as
LD=riscv64-linux-gnu-ld
SRC=./src/Dsir


$(EXE) : ${SRC}/Main.lean ${SRC}/Asm.lean ${SRC}/Types.lean
	lake build

OUTPUT=output

$(OUTPUT).as : $(EXE)
	lake exe dsir > $@

$(OUTPUT).o : $(OUTPUT).as
	$(AS) -g $< -o $@

$(OUTPUT).exe : $(OUTPUT).o
	$(LD) $< -o $@

.PHONY: test
test-$(OUTPUT): $(OUTPUT).exe
	qemu-riscv64 -g 1234 ${PROG} &
	gdb-multiarch -q --batch -x gdb-script.gdb $<

PROG=$(OUTPUT).exe

debug : ${PROG}
	qemu-riscv64 -g 1234 ${PROG} &
	# gdb --batch --ex "run" --ex "print my_variable" --ex "quit" ./my_program
	gdb-multiarch -tui \
	-ex "set architecture riscv:rv64" \
	-ex "set disassemble-next-line on" \
	-ex "set $pc=_start" \
	-ex "target remote :1234" \
	-ex "layout src" \
	-ex "break _start" \
	${PROG}



clean :
	rm -f $(OUTPUT).as $(OUTPUT).o ${PROG} 

