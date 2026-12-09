import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0382
def c33637 : Cut := ⟨33637,[(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,16356497385857339),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]⟩
def f33637 : AnnotatedLeaf := [⟨⟨6818412221774843,[4, 12, 0, 2, 6, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13849461071293652,[4, 0, 2, 6, 1, 11]⟩,.terminal⟩,⟨⟨51389720744859440,[0, 2, 6, 10, 1, 11, 7, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t33637 : CornerProof.Search := .done
def c33644 : Cut := ⟨33644,[(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,14837545641391969),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f33644 : AnnotatedLeaf := [⟨⟨6818412221774843,[4, 12, 0, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13849461071293652,[4, 0, 2, 6, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨51389720744859440,[0, 2, 6, 10, 1, 11, 7, 8, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t33644 : CornerProof.Search := .done
def c33645 : Cut := ⟨33645,[(11790396253380733,14148475504056880),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]⟩
def f33645 : AnnotatedLeaf := [⟨⟨10164567649648701,[8, 9, 1, 11, 7]⟩,.terminal⟩,⟨⟨33624506618932647,[9, 2, 6, 10, 1, 11, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28268519769346586,[8, 9, 2, 6, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t33645 : CornerProof.Search := .done
def c33654 : Cut := ⟨33654,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f33654 : AnnotatedLeaf := [⟨⟨1847228416734035,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31189385512601071,[2, 7, 10, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨39020980108592829,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t33654 : CornerProof.Search := .done
def c33657 : Cut := ⟨33657,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-8159090380113836,-2719696793371279),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f33657 : AnnotatedLeaf := [⟨⟨1847228416734035,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31189385512601071,[2, 7, 10, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨39020980108592829,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t33657 : CornerProof.Search := .done
def c33661 : Cut := ⟨33661,[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-16251605307944148,-12916323731298583),(-10878787173485114,-5439393586742557),(-16129596669143188,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]⟩
def f33661 : AnnotatedLeaf := [⟨⟨8612874591777160,[2, 7, 10, 1, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14424488886282038,[0, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨49020230559868737,[0, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t33661 : CornerProof.Search := .done
def c33665 : Cut := ⟨33665,[(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f33665 : AnnotatedLeaf := [⟨⟨21294465356940769,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15372294542977550,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35390834138009616,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33665 : CornerProof.Search := .done
def c33670 : Cut := ⟨33670,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]⟩
def f33670 : AnnotatedLeaf := [⟨⟨27447689521921585,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8492912244531690,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36116992271474660,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t33670 : CornerProof.Search := .done
def c33678 : Cut := ⟨33678,[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12109053498092422,-11839963420357035),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(0,679924198342819),(-3229080932824647,-2152720621883098)]⟩
def f33678 : AnnotatedLeaf := [⟨⟨24648355587719956,[4, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18165601336399403,[4, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29243637113808576,[2, 7, 10, 1, 11, 4, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t33678 : CornerProof.Search := .done
def c33683 : Cut := ⟨33683,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f33683 : AnnotatedLeaf := [⟨⟨12492370066530266,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31313419618312843,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28251804353084826,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t33683 : CornerProof.Search := .done
def c33686 : Cut := ⟨33686,[(70742377520284405,75458536021636699),(339563412097365133,367860363105478894),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(2719696793371278,4079545190056917),(-4305441243766195,0)]⟩
def f33686 : AnnotatedLeaf := [⟨⟨25626519895006758,[4, 0, 2, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35239599369985276,[2, 7, 10, 1, 3, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨11191474772935900,[2, 10, 1, 3, 4, 0]⟩,(.rotate 1 .terminal)⟩]
def t33686 : CornerProof.Search := .done
def c33687 : Cut := ⟨33687,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-2152720621883098,0)]⟩
def f33687 : AnnotatedLeaf := [⟨⟨29748734864466640,[0, 6, 2, 10, 11, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17075510613194716,[0, 6, 2, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨25233348560266578,[0, 6, 2, 7, 10, 11, 4]⟩,(.rotate 6 .terminal)⟩]
def t33687 : CornerProof.Search := .done
def c33688 : Cut := ⟨33688,[(70742377520284405,75458536021636699),(340889831675870465,341331971535372243),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7265432098855454,-6996342021120067),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33688 : AnnotatedLeaf := [⟨⟨16846954318046905,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7811654898438831,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨47398984821442199,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t33688 : CornerProof.Search := .done
def c33696 : Cut := ⟨33696,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-6674658906936245),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33696 : AnnotatedLeaf := [⟨⟨41851766005022153,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4961081258299096,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25244746774606686,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33696 : CornerProof.Search := .done
def c33702 : Cut := ⟨33702,[(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f33702 : AnnotatedLeaf := [⟨⟨16658589985777284,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨43764977344443937,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11634026707706713,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t33702 : CornerProof.Search := .done
def c33712 : Cut := ⟨33712,[(61310060517579817,63668139768255964),(346637649849393573,350174768725407793),(7074237752028440,7958517471031995),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-679924198342820,0),(-4305441243766195,-2152720621883098)]⟩
def f33712 : AnnotatedLeaf := [⟨⟨9726993442282553,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48013461311521198,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14317139284124183,[0, 9, 6, 2, 1, 5]⟩,(.rotate 4 .terminal)⟩]
def t33712 : CornerProof.Search := .done
def c33714 : Cut := ⟨33714,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]⟩
def f33714 : AnnotatedLeaf := [⟨⟨1638428279411836,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21074144312490281,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨49345021446025818,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33714 : CornerProof.Search := .done
def c33716 : Cut := ⟨33716,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]⟩
def f33716 : AnnotatedLeaf := [⟨⟨38017420483639101,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26171744132899634,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7868429421389200,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t33716 : CornerProof.Search := .done
def cuts : List Cut := [c33637,c33644,c33645,c33654,c33657,c33661,c33665,c33670,c33678,c33683,c33686,c33687,c33688,c33696,c33702,c33712,c33714,c33716]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33637,t33637,c33637.box),(f33644,t33644,c33644.box),(f33645,t33645,c33645.box),(f33654,t33654,c33654.box),(f33657,t33657,c33657.box),(f33661,t33661,c33661.box),(f33665,t33665,c33665.box),(f33670,t33670,c33670.box),(f33678,t33678,c33678.box),(f33683,t33683,c33683.box),(f33686,t33686,c33686.box),(f33687,t33687,c33687.box),(f33688,t33688,c33688.box),(f33696,t33696,c33696.box),(f33702,t33702,c33702.box),(f33712,t33712,c33712.box),(f33714,t33714,c33714.box),(f33716,t33716,c33716.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33637 : FifthStrict.CornerKernel.rawCheck f33637 t33637 c33637.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33637 : StrictCut c33637 := physical c33637 f33637 t33637 check33637
theorem check33644 : FifthStrict.CornerKernel.rawCheck f33644 t33644 c33644.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33644 : StrictCut c33644 := physical c33644 f33644 t33644 check33644
theorem check33645 : FifthStrict.CornerKernel.rawCheck f33645 t33645 c33645.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33645 : StrictCut c33645 := physical c33645 f33645 t33645 check33645
theorem check33654 : FifthStrict.CornerKernel.rawCheck f33654 t33654 c33654.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33654 : StrictCut c33654 := physical c33654 f33654 t33654 check33654
theorem check33657 : FifthStrict.CornerKernel.rawCheck f33657 t33657 c33657.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33657 : StrictCut c33657 := physical c33657 f33657 t33657 check33657
theorem check33661 : FifthStrict.CornerKernel.rawCheck f33661 t33661 c33661.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33661 : StrictCut c33661 := physical c33661 f33661 t33661 check33661
theorem check33665 : FifthStrict.CornerKernel.rawCheck f33665 t33665 c33665.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33665 : StrictCut c33665 := physical c33665 f33665 t33665 check33665
theorem check33670 : FifthStrict.CornerKernel.rawCheck f33670 t33670 c33670.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33670 : StrictCut c33670 := physical c33670 f33670 t33670 check33670
theorem check33678 : FifthStrict.CornerKernel.rawCheck f33678 t33678 c33678.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33678 : StrictCut c33678 := physical c33678 f33678 t33678 check33678
theorem check33683 : FifthStrict.CornerKernel.rawCheck f33683 t33683 c33683.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33683 : StrictCut c33683 := physical c33683 f33683 t33683 check33683
theorem check33686 : FifthStrict.CornerKernel.rawCheck f33686 t33686 c33686.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33686 : StrictCut c33686 := physical c33686 f33686 t33686 check33686
theorem check33687 : FifthStrict.CornerKernel.rawCheck f33687 t33687 c33687.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33687 : StrictCut c33687 := physical c33687 f33687 t33687 check33687
theorem check33688 : FifthStrict.CornerKernel.rawCheck f33688 t33688 c33688.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33688 : StrictCut c33688 := physical c33688 f33688 t33688 check33688
theorem check33696 : FifthStrict.CornerKernel.rawCheck f33696 t33696 c33696.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33696 : StrictCut c33696 := physical c33696 f33696 t33696 check33696
theorem check33702 : FifthStrict.CornerKernel.rawCheck f33702 t33702 c33702.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33702 : StrictCut c33702 := physical c33702 f33702 t33702 check33702
theorem check33712 : FifthStrict.CornerKernel.rawCheck f33712 t33712 c33712.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33712 : StrictCut c33712 := physical c33712 f33712 t33712 check33712
theorem check33714 : FifthStrict.CornerKernel.rawCheck f33714 t33714 c33714.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33714 : StrictCut c33714 := physical c33714 f33714 t33714 check33714
theorem check33716 : FifthStrict.CornerKernel.rawCheck f33716 t33716 c33716.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33716 : StrictCut c33716 := physical c33716 f33716 t33716 check33716
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33637
  · exact area33644
  · exact area33645
  · exact area33654
  · exact area33657
  · exact area33661
  · exact area33665
  · exact area33670
  · exact area33678
  · exact area33683
  · exact area33686
  · exact area33687
  · exact area33688
  · exact area33696
  · exact area33702
  · exact area33712
  · exact area33714
  · exact area33716
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0382
