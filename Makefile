
EXE=.lake/build/bin/minimal
AS=riscv64-linux-gnu-as
LINKER=riscv64-linux-gnu-ld
SRC=./src/Dsir


$(EXE) : ${SRC}/Main.lean ${SRC}/Asm.lean ${SRC}/Types.lean
	lake build

output.as : $(EXE)
	lake exe dsir > $@

output.o : output.as
	$(AS) -g output.as -o output.o  

output.exe : output.o
	$(LINKER) output.o -o output.exe

PROG=output.exe

debug : ${PROG}
	qemu-riscv64 -g 1234 ${PROG} &

	gdb-multiarch -tui \
	-ex "set architecture riscv:rv64" \
	-ex "set disassemble-next-line on" \
	-ex "set $pc=_start" \
	-ex "target remote :1234" \
	-ex "layout src" \
	-ex "break _start" \
	${PROG}

clean :
	rm -f output.as output.o ${PROG} 

