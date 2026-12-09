import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0306
def c19251 : Cut := ⟨19251,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19251 : AnnotatedLeaf := [⟨⟨31505531433028640,[0, 9, 7, 2, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22274488072654993,[0, 9, 7, 8, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18277574532244302,[0, 9, 7, 2, 10, 1, 3, 6]⟩,(.rotate 7 .terminal)⟩]
def t19251 : CornerProof.Search := .done
def c19276 : Cut := ⟨19276,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-1359848396685640,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,0)]⟩
def f19276 : AnnotatedLeaf := [⟨⟨11032631206587368,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26706829918574552,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨34318132912766015,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def t19276 : CornerProof.Search := .done
def c19279 : Cut := ⟨19279,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-1359848396685640,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,0)]⟩
def f19279 : AnnotatedLeaf := [⟨⟨34969022420614911,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨6939632190209057,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30148939427103966,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t19279 : CornerProof.Search := .done
def c19300 : Cut := ⟨19300,[(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(1076360310941548,3229080932824645)]⟩
def f19300 : AnnotatedLeaf := [⟨⟨6302157102499583,[5, 12, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨12648571979257261,[5, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨53106864956171090,[5, 12, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t19300 : CornerProof.Search := .done
def c19312 : Cut := ⟨19312,[(0,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,10526209365857532),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,6268997710932804)]⟩
def f19312 : AnnotatedLeaf := [⟨⟨20926994562956705,[2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4053230945664567,[9, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨47077368529306662,[2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t19312 : CornerProof.Search := .done
def c19313 : Cut := ⟨19313,[(0,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,10763603109415485),(-14278408165199213,-13598483966856393),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19313 : AnnotatedLeaf := [⟨⟨20926994562956705,[2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4053230945664567,[9, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨47077368529306662,[2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t19313 : CornerProof.Search := .done
def c19315 : Cut := ⟨19315,[(0,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f19315 : AnnotatedLeaf := [⟨⟨20926994562956705,[2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4053230945664567,[9, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨47077368529306662,[2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t19315 : CornerProof.Search := .done
def c19319 : Cut := ⟨19319,[(0,4716158501352293),(314803579965265592,316572139403272702),(0,3537118876014220),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f19319 : AnnotatedLeaf := [⟨⟨28307366695118146,[4, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨911053273600567,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42839174069209221,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t19319 : CornerProof.Search := .done
def c19324 : Cut := ⟨19324,[(0,4716158501352293),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]⟩
def f19324 : AnnotatedLeaf := [⟨⟨28307366695118146,[4, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨911053273600567,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42839174069209221,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t19324 : CornerProof.Search := .done
def c19325 : Cut := ⟨19325,[(0,4716158501352293),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f19325 : AnnotatedLeaf := [⟨⟨28307366695118146,[4, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨911053273600567,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42839174069209221,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t19325 : CornerProof.Search := .done
def c19344 : Cut := ⟨19344,[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(11839963420357033,12378143575827807),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f19344 : AnnotatedLeaf := [⟨⟨25121130314709957,[4, 12, 0, 7, 1]⟩,.terminal⟩,⟨⟨43147021794268209,[5, 12, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3789441928949768,[9, 0, 2, 7, 1, 11, 5]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩]
def t19344 : CornerProof.Search := .done
def c19348 : Cut := ⟨19348,[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12378143575827807,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19348 : AnnotatedLeaf := [⟨⟨10101352891493514,[0, 2, 10, 1, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17344643493140962,[5, 0, 2, 7, 10, 1, 11, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨44611597653293459,[0, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t19348 : CornerProof.Search := .done
def c19352 : Cut := ⟨19352,[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19352 : AnnotatedLeaf := [⟨⟨19077196644476872,[4, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18543564764341771,[4, 12, 0, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨34436832629109292,[5, 12, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t19352 : CornerProof.Search := .done
def c19353 : Cut := ⟨19353,[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f19353 : AnnotatedLeaf := [⟨⟨400180423343323,[2, 7, 10, 1, 5, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15818652658486810,[4, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨55838760956097802,[2, 7, 10, 1, 11, 5, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t19353 : CornerProof.Search := .done
def c19365 : Cut := ⟨19365,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f19365 : AnnotatedLeaf := [⟨⟨17982683440330100,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17819978762086746,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨36254931835511089,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19365 : CornerProof.Search := .done
def c19369 : Cut := ⟨19369,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f19369 : AnnotatedLeaf := [⟨⟨17982683440330100,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17819978762086746,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨36254931835511089,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19369 : CornerProof.Search := .done
def c19377 : Cut := ⟨19377,[(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f19377 : AnnotatedLeaf := [⟨⟨29058158590155577,[9, 7, 1, 11, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨16076918244445819,[9, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26922517203326538,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t19377 : CornerProof.Search := .done
def c19378 : Cut := ⟨19378,[(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19378 : AnnotatedLeaf := [⟨⟨29058158590155577,[9, 7, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨16076918244445819,[9, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26922517203326538,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t19378 : CornerProof.Search := .done
def cuts : List Cut := [c19251,c19276,c19279,c19300,c19312,c19313,c19315,c19319,c19324,c19325,c19344,c19348,c19352,c19353,c19365,c19369,c19377,c19378]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19251,t19251,c19251.box),(f19276,t19276,c19276.box),(f19279,t19279,c19279.box),(f19300,t19300,c19300.box),(f19312,t19312,c19312.box),(f19313,t19313,c19313.box),(f19315,t19315,c19315.box),(f19319,t19319,c19319.box),(f19324,t19324,c19324.box),(f19325,t19325,c19325.box),(f19344,t19344,c19344.box),(f19348,t19348,c19348.box),(f19352,t19352,c19352.box),(f19353,t19353,c19353.box),(f19365,t19365,c19365.box),(f19369,t19369,c19369.box),(f19377,t19377,c19377.box),(f19378,t19378,c19378.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19251 : FifthStrict.CornerKernel.rawCheck f19251 t19251 c19251.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19251 : StrictCut c19251 := physical c19251 f19251 t19251 check19251
theorem check19276 : FifthStrict.CornerKernel.rawCheck f19276 t19276 c19276.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19276 : StrictCut c19276 := physical c19276 f19276 t19276 check19276
theorem check19279 : FifthStrict.CornerKernel.rawCheck f19279 t19279 c19279.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19279 : StrictCut c19279 := physical c19279 f19279 t19279 check19279
theorem check19300 : FifthStrict.CornerKernel.rawCheck f19300 t19300 c19300.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19300 : StrictCut c19300 := physical c19300 f19300 t19300 check19300
theorem check19312 : FifthStrict.CornerKernel.rawCheck f19312 t19312 c19312.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19312 : StrictCut c19312 := physical c19312 f19312 t19312 check19312
theorem check19313 : FifthStrict.CornerKernel.rawCheck f19313 t19313 c19313.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19313 : StrictCut c19313 := physical c19313 f19313 t19313 check19313
theorem check19315 : FifthStrict.CornerKernel.rawCheck f19315 t19315 c19315.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19315 : StrictCut c19315 := physical c19315 f19315 t19315 check19315
theorem check19319 : FifthStrict.CornerKernel.rawCheck f19319 t19319 c19319.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19319 : StrictCut c19319 := physical c19319 f19319 t19319 check19319
theorem check19324 : FifthStrict.CornerKernel.rawCheck f19324 t19324 c19324.box = true := check_of_batch batchCheckOK 8 rfl
theorem area19324 : StrictCut c19324 := physical c19324 f19324 t19324 check19324
theorem check19325 : FifthStrict.CornerKernel.rawCheck f19325 t19325 c19325.box = true := check_of_batch batchCheckOK 9 rfl
theorem area19325 : StrictCut c19325 := physical c19325 f19325 t19325 check19325
theorem check19344 : FifthStrict.CornerKernel.rawCheck f19344 t19344 c19344.box = true := check_of_batch batchCheckOK 10 rfl
theorem area19344 : StrictCut c19344 := physical c19344 f19344 t19344 check19344
theorem check19348 : FifthStrict.CornerKernel.rawCheck f19348 t19348 c19348.box = true := check_of_batch batchCheckOK 11 rfl
theorem area19348 : StrictCut c19348 := physical c19348 f19348 t19348 check19348
theorem check19352 : FifthStrict.CornerKernel.rawCheck f19352 t19352 c19352.box = true := check_of_batch batchCheckOK 12 rfl
theorem area19352 : StrictCut c19352 := physical c19352 f19352 t19352 check19352
theorem check19353 : FifthStrict.CornerKernel.rawCheck f19353 t19353 c19353.box = true := check_of_batch batchCheckOK 13 rfl
theorem area19353 : StrictCut c19353 := physical c19353 f19353 t19353 check19353
theorem check19365 : FifthStrict.CornerKernel.rawCheck f19365 t19365 c19365.box = true := check_of_batch batchCheckOK 14 rfl
theorem area19365 : StrictCut c19365 := physical c19365 f19365 t19365 check19365
theorem check19369 : FifthStrict.CornerKernel.rawCheck f19369 t19369 c19369.box = true := check_of_batch batchCheckOK 15 rfl
theorem area19369 : StrictCut c19369 := physical c19369 f19369 t19369 check19369
theorem check19377 : FifthStrict.CornerKernel.rawCheck f19377 t19377 c19377.box = true := check_of_batch batchCheckOK 16 rfl
theorem area19377 : StrictCut c19377 := physical c19377 f19377 t19377 check19377
theorem check19378 : FifthStrict.CornerKernel.rawCheck f19378 t19378 c19378.box = true := check_of_batch batchCheckOK 17 rfl
theorem area19378 : StrictCut c19378 := physical c19378 f19378 t19378 check19378
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19251
  · exact area19276
  · exact area19279
  · exact area19300
  · exact area19312
  · exact area19313
  · exact area19315
  · exact area19319
  · exact area19324
  · exact area19325
  · exact area19344
  · exact area19348
  · exact area19352
  · exact area19353
  · exact area19365
  · exact area19369
  · exact area19377
  · exact area19378
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0306
