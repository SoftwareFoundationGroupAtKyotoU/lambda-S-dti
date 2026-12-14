#ifndef TY_H
#define TY_H

#ifndef STATIC
#include "types.h"

typedef struct ty {
	enum tykind : uint8_t {
		DYN, //0
		BASE_INT, //1
		BASE_BOOL, //2
		BASE_UNIT, //3
		BASE_CHAR, //4
		BASE_FLOAT, //5
		BASE_STRING, //6
		TYFUN, //7
		TYLIST, //8
		TYTUPLE, //9
		TYREF, //10
		TYARRAY, //11
		TYVAR, //12
		#ifndef CAST
		BASE_DUMMY, //13, for occurs check, no value inhabits
		SUBSTITUTED, //14
		#endif
		#ifdef MONOTONIC
		TYBOT, //15, ⊥ of pointed types
		#endif
	} tykind;
	union tydat {
		ty *tv;
		struct tyfun {
			ty *left;
			ty *right;
		} tyfun;
		ty *tylist;
		struct tytuple {
			uint16_t size;
			ty **tys;
		} tytuple;
		ty *tyref;
		ty *tyarray;
	} tydat;
} ty;

extern ty tydyn;
extern ty tyint;
extern ty tybool;
extern ty tyunit;
extern ty tychar;
extern ty tyfloat;
extern ty tystring;
extern ty tyfn;
extern ty tyli;
extern ty tyrf;
extern ty tyar;
#ifndef CAST
extern ty tydummy;
#endif
#ifdef MONOTONIC
extern ty tybot;
#endif

ty *newty(void);

void dti(const ground_ty g, const uint16_t arity, ty *tv);

#ifndef CAST
ty *ty_find_root(ty*);

static inline ty *ty_find(ty *u) { return u->tykind == SUBSTITUTED ? ty_find_root(u) : u; }

void substituted_given(const char*) __attribute__((noreturn));
#endif //CAST

#if defined(CAST) || defined(MONOTONIC)
int ty_equal(ty*, ty*);
ty *get_dyn_tuple_ty(uint16_t);
#endif

#ifdef MONOTONIC
ty *unify_meet_pointed(ty*, ty*);
int ty_is_bottom_free(ty*);
#endif

#endif //STATIC

#endif //TY_H