import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0309
def c19660 : Cut := ⟨19660,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f19660 : AnnotatedLeaf := [⟨⟨16836825813724385,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨26544257997126245,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨28676510227077304,[6, 2, 7, 1, 4, 0, 9]⟩,.terminal⟩]
def t19660 : CornerProof.Search := .done
def c19667 : Cut := ⟨19667,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-420034524286187)]⟩
def f19667 : AnnotatedLeaf := [⟨⟨11770047089783537,[2, 1, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨7011837358199575,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨53275709589944823,[2, 7, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t19667 : CornerProof.Search := .done
def c19684 : Cut := ⟨19684,[(71626657239287959,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-12918559768513574),(-8610882487532389,-7534522176590841),(-13938446066027803,-13598483966856393),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f19684 : AnnotatedLeaf := [⟨⟨16836825813724385,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26544257997126245,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28676510227077304,[6, 2, 7, 1, 4, 0, 9]⟩,(.rotate 4 .terminal)⟩]
def t19684 : CornerProof.Search := .done
def c19702 : Cut := ⟨19702,[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f19702 : AnnotatedLeaf := [⟨⟨2959665010649018,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨37286593595891812,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31811335431387104,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t19702 : CornerProof.Search := .done
def c19708 : Cut := ⟨19708,[(70152857707615368,70742377520284405),(343984810692382908,344426950551884685),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-9518938776799475,-8159090380113836),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f19708 : AnnotatedLeaf := [⟨⟨2959665010649018,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨37286593595891812,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31811335431387104,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t19708 : CornerProof.Search := .done
def c19710 : Cut := ⟨19710,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-7534522176590841,-7265432098855454),(-11728692421413639,-11558711371827934),(-8879972565267777,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f19710 : AnnotatedLeaf := [⟨⟨17335150121299247,[0, 6, 2, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨16121463456446532,[6, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨38600980460182155,[0, 6, 2, 1, 3, 4, 12]⟩,.terminal⟩]
def t19710 : CornerProof.Search := .done
def c19713 : Cut := ⟨19713,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-7534522176590841,-6996342021120067),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f19713 : AnnotatedLeaf := [⟨⟨17335150121299247,[0, 6, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16121463456446532,[6, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨38600980460182155,[0, 6, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t19713 : CornerProof.Search := .done
def c19715 : Cut := ⟨19715,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9858900875970885,-9518938776799475),(-7534522176590841,-6996342021120067),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f19715 : AnnotatedLeaf := [⟨⟨24724648535611007,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27197691680187300,[2, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20135253822129628,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def t19715 : CornerProof.Search := .done
def c19724 : Cut := ⟨19724,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f19724 : AnnotatedLeaf := [⟨⟨9319287026268246,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10302030686513727,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨52436276325145962,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t19724 : CornerProof.Search := .done
def c19741 : Cut := ⟨19741,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f19741 : AnnotatedLeaf := [⟨⟨4412969692872450,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33842631080980948,[6, 2, 1, 11, 3, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨33801993264074536,[6, 2, 10, 1, 11, 8, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t19741 : CornerProof.Search := .done
def c19745 : Cut := ⟨19745,[(0,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f19745 : AnnotatedLeaf := [⟨⟨104770588809642,[8, 12, 0, 2, 6, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨43284372359530972,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28668451089587320,[4, 12, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t19745 : CornerProof.Search := .done
def c19757 : Cut := ⟨19757,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]⟩
def f19757 : AnnotatedLeaf := [⟨⟨19134960389758278,[4, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨52014130926078709,[4, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨908502722090947,[4, 0, 9, 2, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t19757 : CornerProof.Search := .done
def c19765 : Cut := ⟨19765,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f19765 : AnnotatedLeaf := [⟨⟨4841343586631835,[0, 6, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2703546380704369,[0, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨64512704070591731,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t19765 : CornerProof.Search := .done
def c19767 : Cut := ⟨19767,[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f19767 : AnnotatedLeaf := [⟨⟨468366434911187,[9, 6, 2, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35800942692050319,[4, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35788284910966429,[2, 7, 1, 11, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t19767 : CornerProof.Search := .done
def c19769 : Cut := ⟨19769,[(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-8610882487532389,-5022845208855923),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f19769 : AnnotatedLeaf := [⟨⟨40341271948599392,[4, 9, 6, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2955986902818946,[12, 9, 6, 2, 1]⟩,.terminal⟩,⟨⟨28760335186509596,[2, 7, 1, 11, 4, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t19769 : CornerProof.Search := .done
def c19778 : Cut := ⟨19778,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]⟩
def f19778 : AnnotatedLeaf := [⟨⟨5255227707036509,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15895155269328155,[0, 6, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨50907211061563270,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t19778 : CornerProof.Search := .done
def c19788 : Cut := ⟨19788,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f19788 : AnnotatedLeaf := [⟨⟨23502228369747935,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23948945245092332,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24606420423087667,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t19788 : CornerProof.Search := .done
def c19789 : Cut := ⟨19789,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2617163520798919)]⟩
def f19789 : AnnotatedLeaf := [⟨⟨26017725231155761,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29292269533844351,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16747599272927822,[2, 7, 10, 1, 4, 0, 9]⟩,(.rotate 4 .terminal)⟩]
def t19789 : CornerProof.Search := .done
def cuts : List Cut := [c19660,c19667,c19684,c19702,c19708,c19710,c19713,c19715,c19724,c19741,c19745,c19757,c19765,c19767,c19769,c19778,c19788,c19789]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19660,t19660,c19660.box),(f19667,t19667,c19667.box),(f19684,t19684,c19684.box),(f19702,t19702,c19702.box),(f19708,t19708,c19708.box),(f19710,t19710,c19710.box),(f19713,t19713,c19713.box),(f19715,t19715,c19715.box),(f19724,t19724,c19724.box),(f19741,t19741,c19741.box),(f19745,t19745,c19745.box),(f19757,t19757,c19757.box),(f19765,t19765,c19765.box),(f19767,t19767,c19767.box),(f19769,t19769,c19769.box),(f19778,t19778,c19778.box),(f19788,t19788,c19788.box),(f19789,t19789,c19789.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19660 : FifthStrict.CornerKernel.rawCheck f19660 t19660 c19660.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19660 : StrictCut c19660 := physical c19660 f19660 t19660 check19660
theorem check19667 : FifthStrict.CornerKernel.rawCheck f19667 t19667 c19667.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19667 : StrictCut c19667 := physical c19667 f19667 t19667 check19667
theorem check19684 : FifthStrict.CornerKernel.rawCheck f19684 t19684 c19684.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19684 : StrictCut c19684 := physical c19684 f19684 t19684 check19684
theorem check19702 : FifthStrict.CornerKernel.rawCheck f19702 t19702 c19702.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19702 : StrictCut c19702 := physical c19702 f19702 t19702 check19702
theorem check19708 : FifthStrict.CornerKernel.rawCheck f19708 t19708 c19708.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19708 : StrictCut c19708 := physical c19708 f19708 t19708 check19708
theorem check19710 : FifthStrict.CornerKernel.rawCheck f19710 t19710 c19710.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19710 : StrictCut c19710 := physical c19710 f19710 t19710 check19710
theorem check19713 : FifthStrict.CornerKernel.rawCheck f19713 t19713 c19713.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19713 : StrictCut c19713 := physical c19713 f19713 t19713 check19713
theorem check19715 : FifthStrict.CornerKernel.rawCheck f19715 t19715 c19715.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19715 : StrictCut c19715 := physical c19715 f19715 t19715 check19715
theorem check19724 : FifthStrict.CornerKernel.rawCheck f19724 t19724 c19724.box = true := check_of_batch batchCheckOK 8 rfl
theorem area19724 : StrictCut c19724 := physical c19724 f19724 t19724 check19724
theorem check19741 : FifthStrict.CornerKernel.rawCheck f19741 t19741 c19741.box = true := check_of_batch batchCheckOK 9 rfl
theorem area19741 : StrictCut c19741 := physical c19741 f19741 t19741 check19741
theorem check19745 : FifthStrict.CornerKernel.rawCheck f19745 t19745 c19745.box = true := check_of_batch batchCheckOK 10 rfl
theorem area19745 : StrictCut c19745 := physical c19745 f19745 t19745 check19745
theorem check19757 : FifthStrict.CornerKernel.rawCheck f19757 t19757 c19757.box = true := check_of_batch batchCheckOK 11 rfl
theorem area19757 : StrictCut c19757 := physical c19757 f19757 t19757 check19757
theorem check19765 : FifthStrict.CornerKernel.rawCheck f19765 t19765 c19765.box = true := check_of_batch batchCheckOK 12 rfl
theorem area19765 : StrictCut c19765 := physical c19765 f19765 t19765 check19765
theorem check19767 : FifthStrict.CornerKernel.rawCheck f19767 t19767 c19767.box = true := check_of_batch batchCheckOK 13 rfl
theorem area19767 : StrictCut c19767 := physical c19767 f19767 t19767 check19767
theorem check19769 : FifthStrict.CornerKernel.rawCheck f19769 t19769 c19769.box = true := check_of_batch batchCheckOK 14 rfl
theorem area19769 : StrictCut c19769 := physical c19769 f19769 t19769 check19769
theorem check19778 : FifthStrict.CornerKernel.rawCheck f19778 t19778 c19778.box = true := check_of_batch batchCheckOK 15 rfl
theorem area19778 : StrictCut c19778 := physical c19778 f19778 t19778 check19778
theorem check19788 : FifthStrict.CornerKernel.rawCheck f19788 t19788 c19788.box = true := check_of_batch batchCheckOK 16 rfl
theorem area19788 : StrictCut c19788 := physical c19788 f19788 t19788 check19788
theorem check19789 : FifthStrict.CornerKernel.rawCheck f19789 t19789 c19789.box = true := check_of_batch batchCheckOK 17 rfl
theorem area19789 : StrictCut c19789 := physical c19789 f19789 t19789 check19789
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19660
  · exact area19667
  · exact area19684
  · exact area19702
  · exact area19708
  · exact area19710
  · exact area19713
  · exact area19715
  · exact area19724
  · exact area19741
  · exact area19745
  · exact area19757
  · exact area19765
  · exact area19767
  · exact area19769
  · exact area19778
  · exact area19788
  · exact area19789
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0309
