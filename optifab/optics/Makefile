CFLAGS ?= -O3
STRICT = -std=c11 -Wall -Wextra -Werror
SAN = -g -O1 -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all

.PHONY: all sanitise clean
all: libphase.so libalignment.so

lib%.so: %.c %.h
	$(CC) $(CPPFLAGS) $(CFLAGS) $(STRICT) -fPIC -shared $< $(LDFLAGS) -lm -o $@

%_san: %.c %.h ../../tests/optics/%_test.c
	$(CC) $(CPPFLAGS) $(STRICT) $(SAN) -I. $< ../../tests/optics/$*_test.c $(LDFLAGS) -lm -o $@

sanitise: phase_san alignment_san
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 ./phase_san
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 ./alignment_san

clean:
	$(RM) libphase.so libalignment.so phase_san alignment_san
