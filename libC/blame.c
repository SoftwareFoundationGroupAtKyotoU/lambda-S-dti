#include <stdio.h>
#include <stdlib.h>
#include <stdarg.h>

#include "types.h"
#include "blame.h"

void runtime_error(const char *fmt, ...) {
	fflush(stdout);
	va_list ap;
	va_start(ap, fmt);
	vfprintf(stderr, fmt, ap);
	va_end(ap);
	exit(1);
}

#ifndef STATIC

void blame(uint32_t rid, uint8_t polarity) {
	fflush(stdout);
	if(polarity == 1) {
		fprintf(stderr, "Blame on the expression side:\n");
	} else {
		fprintf(stderr, "Blame on the environment side:\n");
	}
	range r = range_list[rid];
	fprintf(stderr, "%sline %d, character %d -- line %d, character %d\n", r.filename, r.startline, r.startchr, r.endline, r.endchr);
	exit(1);
}

#endif
