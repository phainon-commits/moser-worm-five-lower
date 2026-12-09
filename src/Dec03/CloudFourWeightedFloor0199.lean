import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0199
def c3258 : Cut := ⟨3258,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3258 : AnnotatedLeaf := [⟨⟨24523628600832271,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12616428599766416,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34917536837329247,[0, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t3258 : CornerProof.Search := .done
def c3261 : Cut := ⟨3261,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f3261 : AnnotatedLeaf := [⟨⟨24523628600832271,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12616428599766416,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34917536837329247,[0, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t3261 : CornerProof.Search := .done
def c3268 : Cut := ⟨3268,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3268 : AnnotatedLeaf := [⟨⟨9386044730912422,[0, 9, 2, 10, 3, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20158720262477928,[0, 2, 3, 11, 4, 7]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨42512829044537585,[0, 8, 5, 10, 3, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t3268 : CornerProof.Search := .done
def c3273 : Cut := ⟨3273,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f3273 : AnnotatedLeaf := [⟨⟨20998603814644529,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨44309612203015847,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨6749378020267558,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.rotate 1 .terminal)⟩]
def t3273 : CornerProof.Search := .done
def c3334 : Cut := ⟨3334,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f3334 : AnnotatedLeaf := [⟨⟨11594406283564929,[6, 2, 7, 10, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨7745336043181358,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨52717851711181647,[2, 7, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t3334 : CornerProof.Search := .done
def c3340 : Cut := ⟨3340,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f3340 : AnnotatedLeaf := [⟨⟨50753373523916067,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨15982059882289974,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5322160631721893,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t3340 : CornerProof.Search := .done
def c3350 : Cut := ⟨3350,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3350 : AnnotatedLeaf := [⟨⟨22774408600052983,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19155027997352277,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨30128157440522675,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t3350 : CornerProof.Search := .done
def c3354 : Cut := ⟨3354,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3354 : AnnotatedLeaf := [⟨⟨22774408600052983,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19155027997352277,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨30128157440522675,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t3354 : CornerProof.Search := .done
def c3360 : Cut := ⟨3360,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3360 : AnnotatedLeaf := [⟨⟨22774408600052983,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19155027997352277,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨30128157440522675,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t3360 : CornerProof.Search := .done
def c3374 : Cut := ⟨3374,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f3374 : AnnotatedLeaf := [⟨⟨14543197359333654,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨44791979932851762,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12722416745742518,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t3374 : CornerProof.Search := .done
def c3382 : Cut := ⟨3382,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f3382 : AnnotatedLeaf := [⟨⟨14543197359333654,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨44791979932851762,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12722416745742518,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t3382 : CornerProof.Search := .done
def c3425 : Cut := ⟨3425,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(0,1768559438007110),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f3425 : AnnotatedLeaf := [⟨⟨6030062799553566,[12, 0, 6, 2, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨8784157006014790,[12, 0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨57243374232359578,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t3425 : CornerProof.Search := .done
def c3441 : Cut := ⟨3441,[(66026219018932111,68384298269608258),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f3441 : AnnotatedLeaf := [⟨⟨13736190064288137,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30534151110265008,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27787252863374789,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t3441 : CornerProof.Search := .done
def c3490 : Cut := ⟨3490,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f3490 : AnnotatedLeaf := [⟨⟨33374282660468270,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4572205446481225,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34111105930978440,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t3490 : CornerProof.Search := .done
def c3491 : Cut := ⟨3491,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f3491 : AnnotatedLeaf := [⟨⟨14269858189393039,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5490746584055190,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨52296989264479706,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3491 : CornerProof.Search := .done
def c3498 : Cut := ⟨3498,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f3498 : AnnotatedLeaf := [⟨⟨13328554274035274,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4053133523797428,[9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨54675906240095232,[9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t3498 : CornerProof.Search := .done
def c3528 : Cut := ⟨3528,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3528 : AnnotatedLeaf := [⟨⟨199519839786054,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨36249820646250791,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35608253551891090,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t3528 : CornerProof.Search := .done
def c3530 : Cut := ⟨3530,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3530 : AnnotatedLeaf := [⟨⟨199519839786054,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨36249820646250791,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35608253551891090,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t3530 : CornerProof.Search := .done
def cuts : List Cut := [c3258,c3261,c3268,c3273,c3334,c3340,c3350,c3354,c3360,c3374,c3382,c3425,c3441,c3490,c3491,c3498,c3528,c3530]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3258,t3258,c3258.box),(f3261,t3261,c3261.box),(f3268,t3268,c3268.box),(f3273,t3273,c3273.box),(f3334,t3334,c3334.box),(f3340,t3340,c3340.box),(f3350,t3350,c3350.box),(f3354,t3354,c3354.box),(f3360,t3360,c3360.box),(f3374,t3374,c3374.box),(f3382,t3382,c3382.box),(f3425,t3425,c3425.box),(f3441,t3441,c3441.box),(f3490,t3490,c3490.box),(f3491,t3491,c3491.box),(f3498,t3498,c3498.box),(f3528,t3528,c3528.box),(f3530,t3530,c3530.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3258 : FifthStrict.CornerKernel.rawCheck f3258 t3258 c3258.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3258 : StrictCut c3258 := physical c3258 f3258 t3258 check3258
theorem check3261 : FifthStrict.CornerKernel.rawCheck f3261 t3261 c3261.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3261 : StrictCut c3261 := physical c3261 f3261 t3261 check3261
theorem check3268 : FifthStrict.CornerKernel.rawCheck f3268 t3268 c3268.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3268 : StrictCut c3268 := physical c3268 f3268 t3268 check3268
theorem check3273 : FifthStrict.CornerKernel.rawCheck f3273 t3273 c3273.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3273 : StrictCut c3273 := physical c3273 f3273 t3273 check3273
theorem check3334 : FifthStrict.CornerKernel.rawCheck f3334 t3334 c3334.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3334 : StrictCut c3334 := physical c3334 f3334 t3334 check3334
theorem check3340 : FifthStrict.CornerKernel.rawCheck f3340 t3340 c3340.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3340 : StrictCut c3340 := physical c3340 f3340 t3340 check3340
theorem check3350 : FifthStrict.CornerKernel.rawCheck f3350 t3350 c3350.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3350 : StrictCut c3350 := physical c3350 f3350 t3350 check3350
theorem check3354 : FifthStrict.CornerKernel.rawCheck f3354 t3354 c3354.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3354 : StrictCut c3354 := physical c3354 f3354 t3354 check3354
theorem check3360 : FifthStrict.CornerKernel.rawCheck f3360 t3360 c3360.box = true := check_of_batch batchCheckOK 8 rfl
theorem area3360 : StrictCut c3360 := physical c3360 f3360 t3360 check3360
theorem check3374 : FifthStrict.CornerKernel.rawCheck f3374 t3374 c3374.box = true := check_of_batch batchCheckOK 9 rfl
theorem area3374 : StrictCut c3374 := physical c3374 f3374 t3374 check3374
theorem check3382 : FifthStrict.CornerKernel.rawCheck f3382 t3382 c3382.box = true := check_of_batch batchCheckOK 10 rfl
theorem area3382 : StrictCut c3382 := physical c3382 f3382 t3382 check3382
theorem check3425 : FifthStrict.CornerKernel.rawCheck f3425 t3425 c3425.box = true := check_of_batch batchCheckOK 11 rfl
theorem area3425 : StrictCut c3425 := physical c3425 f3425 t3425 check3425
theorem check3441 : FifthStrict.CornerKernel.rawCheck f3441 t3441 c3441.box = true := check_of_batch batchCheckOK 12 rfl
theorem area3441 : StrictCut c3441 := physical c3441 f3441 t3441 check3441
theorem check3490 : FifthStrict.CornerKernel.rawCheck f3490 t3490 c3490.box = true := check_of_batch batchCheckOK 13 rfl
theorem area3490 : StrictCut c3490 := physical c3490 f3490 t3490 check3490
theorem check3491 : FifthStrict.CornerKernel.rawCheck f3491 t3491 c3491.box = true := check_of_batch batchCheckOK 14 rfl
theorem area3491 : StrictCut c3491 := physical c3491 f3491 t3491 check3491
theorem check3498 : FifthStrict.CornerKernel.rawCheck f3498 t3498 c3498.box = true := check_of_batch batchCheckOK 15 rfl
theorem area3498 : StrictCut c3498 := physical c3498 f3498 t3498 check3498
theorem check3528 : FifthStrict.CornerKernel.rawCheck f3528 t3528 c3528.box = true := check_of_batch batchCheckOK 16 rfl
theorem area3528 : StrictCut c3528 := physical c3528 f3528 t3528 check3528
theorem check3530 : FifthStrict.CornerKernel.rawCheck f3530 t3530 c3530.box = true := check_of_batch batchCheckOK 17 rfl
theorem area3530 : StrictCut c3530 := physical c3530 f3530 t3530 check3530
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3258
  · exact area3261
  · exact area3268
  · exact area3273
  · exact area3334
  · exact area3340
  · exact area3350
  · exact area3354
  · exact area3360
  · exact area3374
  · exact area3382
  · exact area3425
  · exact area3441
  · exact area3490
  · exact area3491
  · exact area3498
  · exact area3528
  · exact area3530
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0199
