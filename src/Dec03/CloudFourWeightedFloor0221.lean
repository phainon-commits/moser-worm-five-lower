import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0221
def c6267 : Cut := ⟨6267,[(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6267 : AnnotatedLeaf := [⟨⟨32739439332265843,[2, 1, 8, 4, 5, 9]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16910342862271957,[4, 9, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22407811843390134,[4, 9, 2, 7, 1]⟩,.terminal⟩]
def t6267 : CornerProof.Search := .done
def c6268 : Cut := ⟨6268,[(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6268 : AnnotatedLeaf := [⟨⟨25267286750309720,[9, 2, 7, 10, 1, 4, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7178558382619416,[9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨39611748904998799,[9, 0, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 4 true (.side 9 true) .terminal .terminal))⟩]
def t6268 : CornerProof.Search := .done
def c6272 : Cut := ⟨6272,[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12645807994065155,-10763603109415486),(-20416622153601109,-16318180760227671),(-15477499942681913,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-321919463092264)]⟩
def f6272 : AnnotatedLeaf := [⟨⟨40108273934450534,[0, 8, 2, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11126458779911072,[0, 8, 2, 5, 10, 1, 12]⟩,.terminal⟩,⟨⟨20822861323566328,[9, 8, 2, 5, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩]
def t6272 : CornerProof.Search := .done
def c6312 : Cut := ⟨6312,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6312 : AnnotatedLeaf := [⟨⟨32438476051398135,[0, 9, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10717367148745634,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28901750837784166,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t6312 : CornerProof.Search := .done
def c6316 : Cut := ⟨6316,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6316 : AnnotatedLeaf := [⟨⟨32438476051398135,[0, 9, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10717367148745634,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28901750837784166,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t6316 : CornerProof.Search := .done
def c6322 : Cut := ⟨6322,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f6322 : AnnotatedLeaf := [⟨⟨33124809325960987,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3250188835903769,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35682595876063179,[2, 7, 10, 3, 4, 5, 12, 0]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t6322 : CornerProof.Search := .done
def c6330 : Cut := ⟨6330,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f6330 : AnnotatedLeaf := [⟨⟨2071066901874356,[12, 9, 6, 2, 1]⟩,.terminal⟩,⟨⟨60098901608104984,[9, 6, 2, 7, 1, 8, 12]⟩,.terminal⟩,⟨⟨9887625527948595,[9, 6, 2, 7, 1, 8, 4, 12]⟩,.terminal⟩]
def t6330 : CornerProof.Search := .done
def c6338 : Cut := ⟨6338,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f6338 : AnnotatedLeaf := [⟨⟨23417845372805185,[6, 2, 7, 10, 1, 11, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨46767686679467453,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨1872061985655296,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6338 : CornerProof.Search := .done
def c6339 : Cut := ⟨6339,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f6339 : AnnotatedLeaf := [⟨⟨5077388988490151,[9, 6, 2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨26837311908622856,[9, 6, 2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨40142893140814928,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t6339 : CornerProof.Search := .done
def c6345 : Cut := ⟨6345,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f6345 : AnnotatedLeaf := [⟨⟨39237486661482196,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨1852526595450862,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30967580780994877,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t6345 : CornerProof.Search := .done
def c6346 : Cut := ⟨6346,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f6346 : AnnotatedLeaf := [⟨⟨39237486661482196,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨1852526595450862,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30967580780994877,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t6346 : CornerProof.Search := .done
def c6347 : Cut := ⟨6347,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f6347 : AnnotatedLeaf := [⟨⟨16135321284701530,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3314435819093550,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨52607836934132854,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t6347 : CornerProof.Search := .done
def c6348 : Cut := ⟨6348,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f6348 : AnnotatedLeaf := [⟨⟨15999227475936382,[6, 2, 10, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨20728320535209468,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨35330046026782084,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6348 : CornerProof.Search := .done
def c6350 : Cut := ⟨6350,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f6350 : AnnotatedLeaf := [⟨⟨11621229062832795,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨36778579775704264,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23657785199390875,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩]
def t6350 : CornerProof.Search := .done
def c6351 : Cut := ⟨6351,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f6351 : AnnotatedLeaf := [⟨⟨39237486661482196,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨1852526595450862,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30967580780994877,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t6351 : CornerProof.Search := .done
def c6362 : Cut := ⟨6362,[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f6362 : AnnotatedLeaf := [⟨⟨6539580101440716,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨27947142827879834,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨37570871108607385,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩]
def t6362 : CornerProof.Search := .done
def c6363 : Cut := ⟨6363,[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f6363 : AnnotatedLeaf := [⟨⟨6539580101440716,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27947142827879834,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨37570871108607385,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t6363 : CornerProof.Search := .done
def c6369 : Cut := ⟨6369,[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f6369 : AnnotatedLeaf := [⟨⟨6539580101440716,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27947142827879834,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨37570871108607385,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩]
def t6369 : CornerProof.Search := .done
def cuts : List Cut := [c6267,c6268,c6272,c6312,c6316,c6322,c6330,c6338,c6339,c6345,c6346,c6347,c6348,c6350,c6351,c6362,c6363,c6369]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6267,t6267,c6267.box),(f6268,t6268,c6268.box),(f6272,t6272,c6272.box),(f6312,t6312,c6312.box),(f6316,t6316,c6316.box),(f6322,t6322,c6322.box),(f6330,t6330,c6330.box),(f6338,t6338,c6338.box),(f6339,t6339,c6339.box),(f6345,t6345,c6345.box),(f6346,t6346,c6346.box),(f6347,t6347,c6347.box),(f6348,t6348,c6348.box),(f6350,t6350,c6350.box),(f6351,t6351,c6351.box),(f6362,t6362,c6362.box),(f6363,t6363,c6363.box),(f6369,t6369,c6369.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6267 : FifthStrict.CornerKernel.rawCheck f6267 t6267 c6267.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6267 : StrictCut c6267 := physical c6267 f6267 t6267 check6267
theorem check6268 : FifthStrict.CornerKernel.rawCheck f6268 t6268 c6268.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6268 : StrictCut c6268 := physical c6268 f6268 t6268 check6268
theorem check6272 : FifthStrict.CornerKernel.rawCheck f6272 t6272 c6272.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6272 : StrictCut c6272 := physical c6272 f6272 t6272 check6272
theorem check6312 : FifthStrict.CornerKernel.rawCheck f6312 t6312 c6312.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6312 : StrictCut c6312 := physical c6312 f6312 t6312 check6312
theorem check6316 : FifthStrict.CornerKernel.rawCheck f6316 t6316 c6316.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6316 : StrictCut c6316 := physical c6316 f6316 t6316 check6316
theorem check6322 : FifthStrict.CornerKernel.rawCheck f6322 t6322 c6322.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6322 : StrictCut c6322 := physical c6322 f6322 t6322 check6322
theorem check6330 : FifthStrict.CornerKernel.rawCheck f6330 t6330 c6330.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6330 : StrictCut c6330 := physical c6330 f6330 t6330 check6330
theorem check6338 : FifthStrict.CornerKernel.rawCheck f6338 t6338 c6338.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6338 : StrictCut c6338 := physical c6338 f6338 t6338 check6338
theorem check6339 : FifthStrict.CornerKernel.rawCheck f6339 t6339 c6339.box = true := check_of_batch batchCheckOK 8 rfl
theorem area6339 : StrictCut c6339 := physical c6339 f6339 t6339 check6339
theorem check6345 : FifthStrict.CornerKernel.rawCheck f6345 t6345 c6345.box = true := check_of_batch batchCheckOK 9 rfl
theorem area6345 : StrictCut c6345 := physical c6345 f6345 t6345 check6345
theorem check6346 : FifthStrict.CornerKernel.rawCheck f6346 t6346 c6346.box = true := check_of_batch batchCheckOK 10 rfl
theorem area6346 : StrictCut c6346 := physical c6346 f6346 t6346 check6346
theorem check6347 : FifthStrict.CornerKernel.rawCheck f6347 t6347 c6347.box = true := check_of_batch batchCheckOK 11 rfl
theorem area6347 : StrictCut c6347 := physical c6347 f6347 t6347 check6347
theorem check6348 : FifthStrict.CornerKernel.rawCheck f6348 t6348 c6348.box = true := check_of_batch batchCheckOK 12 rfl
theorem area6348 : StrictCut c6348 := physical c6348 f6348 t6348 check6348
theorem check6350 : FifthStrict.CornerKernel.rawCheck f6350 t6350 c6350.box = true := check_of_batch batchCheckOK 13 rfl
theorem area6350 : StrictCut c6350 := physical c6350 f6350 t6350 check6350
theorem check6351 : FifthStrict.CornerKernel.rawCheck f6351 t6351 c6351.box = true := check_of_batch batchCheckOK 14 rfl
theorem area6351 : StrictCut c6351 := physical c6351 f6351 t6351 check6351
theorem check6362 : FifthStrict.CornerKernel.rawCheck f6362 t6362 c6362.box = true := check_of_batch batchCheckOK 15 rfl
theorem area6362 : StrictCut c6362 := physical c6362 f6362 t6362 check6362
theorem check6363 : FifthStrict.CornerKernel.rawCheck f6363 t6363 c6363.box = true := check_of_batch batchCheckOK 16 rfl
theorem area6363 : StrictCut c6363 := physical c6363 f6363 t6363 check6363
theorem check6369 : FifthStrict.CornerKernel.rawCheck f6369 t6369 c6369.box = true := check_of_batch batchCheckOK 17 rfl
theorem area6369 : StrictCut c6369 := physical c6369 f6369 t6369 check6369
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6267
  · exact area6268
  · exact area6272
  · exact area6312
  · exact area6316
  · exact area6322
  · exact area6330
  · exact area6338
  · exact area6339
  · exact area6345
  · exact area6346
  · exact area6347
  · exact area6348
  · exact area6350
  · exact area6351
  · exact area6362
  · exact area6363
  · exact area6369
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0221
