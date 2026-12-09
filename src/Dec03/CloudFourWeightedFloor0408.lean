import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0408
def c3264 : Cut := ⟨3264,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3264 : AnnotatedLeaf := [⟨⟨2801821697987433,[0, 9, 8, 2, 10, 3, 4, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨26743568941947183,[0, 9, 2, 3, 4, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11972381066847148,[0, 8, 5, 3, 4, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨30539822331146170,[0, 9, 8, 3, 11, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t3264 : CornerProof.Search := .done
def c3294 : Cut := ⟨3294,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(6189958033024885,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f3294 : AnnotatedLeaf := [⟨⟨34379561757771105,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1157863070290779,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨21445237895366660,[2, 7, 1, 11, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15074931314499390,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3294 : CornerProof.Search := .done
def c3307 : Cut := ⟨3307,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f3307 : AnnotatedLeaf := [⟨⟨7159908659463210,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1773394532718873,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,.terminal⟩,⟨⟨6336275875209659,[2, 7, 10, 1, 3, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨56788014970536192,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,.terminal⟩]
def t3307 : CornerProof.Search := .done
def c3328 : Cut := ⟨3328,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f3328 : AnnotatedLeaf := [⟨⟨6503911520334347,[0, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8020499559542490,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29706161004123617,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27827021953927479,[0, 6, 2, 7, 10, 1, 8, 5, 12, 4]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t3328 : CornerProof.Search := .done
def c3333 : Cut := ⟨3333,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f3333 : AnnotatedLeaf := [⟨⟨9428901542612285,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨5802729082954113,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨4505211767416694,[0, 6, 2, 7, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨52320751644944841,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩]
def t3333 : CornerProof.Search := .done
def c3359 : Cut := ⟨3359,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-160610612503018)]⟩
def f3359 : AnnotatedLeaf := [⟨⟨26395912740049987,[6, 2, 10, 1, 12, 0]⟩,.terminal⟩,⟨⟨18756441343873884,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15712497338892540,[0, 6, 2, 7, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨11192742615111523,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t3359 : CornerProof.Search := .done
def c3371 : Cut := ⟨3371,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f3371 : AnnotatedLeaf := [⟨⟨10105153136945480,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15359848626592426,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1447910450733752,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨45144681823656277,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3371 : CornerProof.Search := .done
def c3385 : Cut := ⟨3385,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f3385 : AnnotatedLeaf := [⟨⟨2990707422160558,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨1185445780539776,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨54575969634981624,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13305471200245976,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t3385 : CornerProof.Search := .done
def c3392 : Cut := ⟨3392,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f3392 : AnnotatedLeaf := [⟨⟨56464898574018943,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6670591111637616,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2809015928176179,[0, 6, 2, 7, 10, 1, 3, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6113088424095195,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3392 : CornerProof.Search := .done
def c3394 : Cut := ⟨3394,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3394 : AnnotatedLeaf := [⟨⟨41195450491740596,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17077810420443841,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10994626612367142,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2789706513376354,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t3394 : CornerProof.Search := .done
def c3399 : Cut := ⟨3399,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f3399 : AnnotatedLeaf := [⟨⟨11532230728436551,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11743209599172081,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31947086822465383,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16835066887853919,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t3399 : CornerProof.Search := .done
def c3407 : Cut := ⟨3407,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f3407 : AnnotatedLeaf := [⟨⟨11532230728436551,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11743209599172081,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31947086822465383,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16835066887853919,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t3407 : CornerProof.Search := .done
def c3411 : Cut := ⟨3411,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f3411 : AnnotatedLeaf := [⟨⟨15411099734467090,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2392392970679718,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5549968847097518,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨48704132485683608,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩]
def t3411 : CornerProof.Search := .done
def c3413 : Cut := ⟨3413,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f3413 : AnnotatedLeaf := [⟨⟨21890500597849561,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨768407195609310,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37559076254771175,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11839609989697887,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t3413 : CornerProof.Search := .done
def c3427 : Cut := ⟨3427,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f3427 : AnnotatedLeaf := [⟨⟨40431765797928128,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨24727359389628948,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨684517238774272,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6213951611596586,[6, 2, 7, 1, 8, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t3427 : CornerProof.Search := .done
def c3428 : Cut := ⟨3428,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f3428 : AnnotatedLeaf := [⟨⟨24235698200444539,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1731591542743473,[12, 0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35659696693253865,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10430607601486057,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t3428 : CornerProof.Search := .done
def c3432 : Cut := ⟨3432,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f3432 : AnnotatedLeaf := [⟨⟨8139484653558134,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24103435093390200,[2, 7, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨32568261513086495,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7246412777893104,[6, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩]
def t3432 : CornerProof.Search := .done
def c3436 : Cut := ⟨3436,[(66026219018932111,68384298269608258),(344869090411386463,346637649849393573),(0,1768559438007110),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f3436 : AnnotatedLeaf := [⟨⟨24235698200444539,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1731591542743473,[12, 0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35659696693253865,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10430607601486057,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t3436 : CornerProof.Search := .done
def cuts : List Cut := [c3264,c3294,c3307,c3328,c3333,c3359,c3371,c3385,c3392,c3394,c3399,c3407,c3411,c3413,c3427,c3428,c3432,c3436]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3264,t3264,c3264.box),(f3294,t3294,c3294.box),(f3307,t3307,c3307.box),(f3328,t3328,c3328.box),(f3333,t3333,c3333.box),(f3359,t3359,c3359.box),(f3371,t3371,c3371.box),(f3385,t3385,c3385.box),(f3392,t3392,c3392.box),(f3394,t3394,c3394.box),(f3399,t3399,c3399.box),(f3407,t3407,c3407.box),(f3411,t3411,c3411.box),(f3413,t3413,c3413.box),(f3427,t3427,c3427.box),(f3428,t3428,c3428.box),(f3432,t3432,c3432.box),(f3436,t3436,c3436.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3264 : FifthStrict.CornerKernel.rawCheck f3264 t3264 c3264.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3264 : StrictCut c3264 := physical c3264 f3264 t3264 check3264
theorem check3294 : FifthStrict.CornerKernel.rawCheck f3294 t3294 c3294.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3294 : StrictCut c3294 := physical c3294 f3294 t3294 check3294
theorem check3307 : FifthStrict.CornerKernel.rawCheck f3307 t3307 c3307.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3307 : StrictCut c3307 := physical c3307 f3307 t3307 check3307
theorem check3328 : FifthStrict.CornerKernel.rawCheck f3328 t3328 c3328.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3328 : StrictCut c3328 := physical c3328 f3328 t3328 check3328
theorem check3333 : FifthStrict.CornerKernel.rawCheck f3333 t3333 c3333.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3333 : StrictCut c3333 := physical c3333 f3333 t3333 check3333
theorem check3359 : FifthStrict.CornerKernel.rawCheck f3359 t3359 c3359.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3359 : StrictCut c3359 := physical c3359 f3359 t3359 check3359
theorem check3371 : FifthStrict.CornerKernel.rawCheck f3371 t3371 c3371.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3371 : StrictCut c3371 := physical c3371 f3371 t3371 check3371
theorem check3385 : FifthStrict.CornerKernel.rawCheck f3385 t3385 c3385.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3385 : StrictCut c3385 := physical c3385 f3385 t3385 check3385
theorem check3392 : FifthStrict.CornerKernel.rawCheck f3392 t3392 c3392.box = true := check_of_batch batchCheckOK 8 rfl
theorem area3392 : StrictCut c3392 := physical c3392 f3392 t3392 check3392
theorem check3394 : FifthStrict.CornerKernel.rawCheck f3394 t3394 c3394.box = true := check_of_batch batchCheckOK 9 rfl
theorem area3394 : StrictCut c3394 := physical c3394 f3394 t3394 check3394
theorem check3399 : FifthStrict.CornerKernel.rawCheck f3399 t3399 c3399.box = true := check_of_batch batchCheckOK 10 rfl
theorem area3399 : StrictCut c3399 := physical c3399 f3399 t3399 check3399
theorem check3407 : FifthStrict.CornerKernel.rawCheck f3407 t3407 c3407.box = true := check_of_batch batchCheckOK 11 rfl
theorem area3407 : StrictCut c3407 := physical c3407 f3407 t3407 check3407
theorem check3411 : FifthStrict.CornerKernel.rawCheck f3411 t3411 c3411.box = true := check_of_batch batchCheckOK 12 rfl
theorem area3411 : StrictCut c3411 := physical c3411 f3411 t3411 check3411
theorem check3413 : FifthStrict.CornerKernel.rawCheck f3413 t3413 c3413.box = true := check_of_batch batchCheckOK 13 rfl
theorem area3413 : StrictCut c3413 := physical c3413 f3413 t3413 check3413
theorem check3427 : FifthStrict.CornerKernel.rawCheck f3427 t3427 c3427.box = true := check_of_batch batchCheckOK 14 rfl
theorem area3427 : StrictCut c3427 := physical c3427 f3427 t3427 check3427
theorem check3428 : FifthStrict.CornerKernel.rawCheck f3428 t3428 c3428.box = true := check_of_batch batchCheckOK 15 rfl
theorem area3428 : StrictCut c3428 := physical c3428 f3428 t3428 check3428
theorem check3432 : FifthStrict.CornerKernel.rawCheck f3432 t3432 c3432.box = true := check_of_batch batchCheckOK 16 rfl
theorem area3432 : StrictCut c3432 := physical c3432 f3432 t3432 check3432
theorem check3436 : FifthStrict.CornerKernel.rawCheck f3436 t3436 c3436.box = true := check_of_batch batchCheckOK 17 rfl
theorem area3436 : StrictCut c3436 := physical c3436 f3436 t3436 check3436
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3264
  · exact area3294
  · exact area3307
  · exact area3328
  · exact area3333
  · exact area3359
  · exact area3371
  · exact area3385
  · exact area3392
  · exact area3394
  · exact area3399
  · exact area3407
  · exact area3411
  · exact area3413
  · exact area3427
  · exact area3428
  · exact area3432
  · exact area3436
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0408
