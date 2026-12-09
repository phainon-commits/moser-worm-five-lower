import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0295
def c17821 : Cut := ⟨17821,[(0,4716158501352293),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(10763603109415485,11839963420357033),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f17821 : AnnotatedLeaf := [⟨⟨17657075204883846,[8, 0, 6, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20552675249825624,[0, 6, 1, 11, 7, 4, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨33847843583218464,[8, 0, 2, 6, 10, 1, 7, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t17821 : CornerProof.Search := .done
def c17832 : Cut := ⟨17832,[(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-15881440403339730,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,13185413809033969),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f17832 : AnnotatedLeaf := [⟨⟨19449471755722691,[9, 6, 1, 11, 8, 12]⟩,.terminal⟩,⟨⟨16507902568664417,[8, 0, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36100219713540827,[9, 6, 10, 1, 11, 7, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t17832 : CornerProof.Search := .done
def c17834 : Cut := ⟨17834,[(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f17834 : AnnotatedLeaf := [⟨⟨12445468931492483,[9, 2, 6, 10, 1, 8, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨30828014732945823,[8, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28784110373489628,[9, 6, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t17834 : CornerProof.Search := .done
def c17839 : Cut := ⟨17839,[(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,16520655393714844),(-4079545190056918,-2719696793371279),(0,2152720621883097)]⟩
def f17839 : AnnotatedLeaf := [⟨⟨11026471302136073,[0, 9, 6, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28857883442668817,[2, 6, 10, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32173239293123044,[0, 9, 6, 10, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17839 : CornerProof.Search := .done
def c17896 : Cut := ⟨17896,[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]⟩
def f17896 : AnnotatedLeaf := [⟨⟨28240766743186051,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14264421169956922,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨29552406124784961,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩]
def t17896 : CornerProof.Search := .done
def c17897 : Cut := ⟨17897,[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-8527949961402257,-4305441243766195)]⟩
def f17897 : AnnotatedLeaf := [⟨⟨12644895744924634,[2, 10, 11, 8, 5, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19565804417841283,[0, 2, 10, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨39846893875162017,[2, 7, 10, 11, 4, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t17897 : CornerProof.Search := .done
def c17899 : Cut := ⟨17899,[(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]⟩
def f17899 : AnnotatedLeaf := [⟨⟨28240766743186051,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14264421169956922,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨29552406124784961,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩]
def t17899 : CornerProof.Search := .done
def c17901 : Cut := ⟨17901,[(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]⟩
def f17901 : AnnotatedLeaf := [⟨⟨28240766743186051,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14264421169956922,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨29552406124784961,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 3 true (.side 1 true) .terminal .terminal))⟩]
def t17901 : CornerProof.Search := .done
def c17902 : Cut := ⟨17902,[(70742377520284405,73100456770960552),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-8527949961402257,-4305441243766195)]⟩
def f17902 : AnnotatedLeaf := [⟨⟨523504977926603,[2, 10, 11, 8, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨22688180159571556,[2, 7, 10, 11, 4, 0, 6]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨48845908900429775,[0, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t17902 : CornerProof.Search := .done
def c17903 : Cut := ⟨17903,[(70742377520284405,73100456770960552),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8142100280303603,-4305441243766195)]⟩
def f17903 : AnnotatedLeaf := [⟨⟨28240766743186051,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14264421169956922,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨29552406124784961,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩]
def t17903 : CornerProof.Search := .done
def c17909 : Cut := ⟨17909,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,2719696793371278),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f17909 : AnnotatedLeaf := [⟨⟨16358083589674894,[6, 2, 7, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13820776672489410,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨41878733775763630,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17909 : CornerProof.Search := .done
def c17910 : Cut := ⟨17910,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,2719696793371278),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f17910 : AnnotatedLeaf := [⟨⟨16358083589674894,[6, 2, 7, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13820776672489410,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨41878733775763630,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17910 : CornerProof.Search := .done
def c17944 : Cut := ⟨17944,[(58951981266903670,61310060517579817),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f17944 : AnnotatedLeaf := [⟨⟨25733897187977900,[0, 9, 2, 6, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32262063287937248,[0, 9, 5, 6, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14061633562012787,[2, 10, 1, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t17944 : CornerProof.Search := .done
def c17945 : Cut := ⟨17945,[(58951981266903670,61310060517579817),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f17945 : AnnotatedLeaf := [⟨⟨25733897187977900,[0, 9, 2, 6, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32262063287937248,[0, 9, 5, 6, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14061633562012787,[2, 10, 1, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t17945 : CornerProof.Search := .done
def c17953 : Cut := ⟨17953,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]⟩
def f17953 : AnnotatedLeaf := [⟨⟨33178457645874105,[0, 9, 8, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨29473770075204529,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9405366316849301,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t17953 : CornerProof.Search := .done
def c17970 : Cut := ⟨17970,[(70742377520284405,75458536021636699),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17970 : AnnotatedLeaf := [⟨⟨17179946062134489,[0, 9, 2, 5, 10, 1, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21801609967665902,[0, 9, 2, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨33076038008127544,[0, 8, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17970 : CornerProof.Search := .done
def c17975 : Cut := ⟨17975,[(70742377520284405,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17975 : AnnotatedLeaf := [⟨⟨21741793157415167,[0, 9, 2, 5, 10, 1, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28701865997382559,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨21613934883130209,[0, 8, 2, 5, 10, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t17975 : CornerProof.Search := .done
def c17978 : Cut := ⟨17978,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17978 : AnnotatedLeaf := [⟨⟨21444874797150303,[2, 7, 11, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27834515655477048,[0, 9, 6, 2, 7, 10, 3, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨22778203585300584,[0, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t17978 : CornerProof.Search := .done
def cuts : List Cut := [c17821,c17832,c17834,c17839,c17896,c17897,c17899,c17901,c17902,c17903,c17909,c17910,c17944,c17945,c17953,c17970,c17975,c17978]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17821,t17821,c17821.box),(f17832,t17832,c17832.box),(f17834,t17834,c17834.box),(f17839,t17839,c17839.box),(f17896,t17896,c17896.box),(f17897,t17897,c17897.box),(f17899,t17899,c17899.box),(f17901,t17901,c17901.box),(f17902,t17902,c17902.box),(f17903,t17903,c17903.box),(f17909,t17909,c17909.box),(f17910,t17910,c17910.box),(f17944,t17944,c17944.box),(f17945,t17945,c17945.box),(f17953,t17953,c17953.box),(f17970,t17970,c17970.box),(f17975,t17975,c17975.box),(f17978,t17978,c17978.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17821 : FifthStrict.CornerKernel.rawCheck f17821 t17821 c17821.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17821 : StrictCut c17821 := physical c17821 f17821 t17821 check17821
theorem check17832 : FifthStrict.CornerKernel.rawCheck f17832 t17832 c17832.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17832 : StrictCut c17832 := physical c17832 f17832 t17832 check17832
theorem check17834 : FifthStrict.CornerKernel.rawCheck f17834 t17834 c17834.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17834 : StrictCut c17834 := physical c17834 f17834 t17834 check17834
theorem check17839 : FifthStrict.CornerKernel.rawCheck f17839 t17839 c17839.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17839 : StrictCut c17839 := physical c17839 f17839 t17839 check17839
theorem check17896 : FifthStrict.CornerKernel.rawCheck f17896 t17896 c17896.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17896 : StrictCut c17896 := physical c17896 f17896 t17896 check17896
theorem check17897 : FifthStrict.CornerKernel.rawCheck f17897 t17897 c17897.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17897 : StrictCut c17897 := physical c17897 f17897 t17897 check17897
theorem check17899 : FifthStrict.CornerKernel.rawCheck f17899 t17899 c17899.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17899 : StrictCut c17899 := physical c17899 f17899 t17899 check17899
theorem check17901 : FifthStrict.CornerKernel.rawCheck f17901 t17901 c17901.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17901 : StrictCut c17901 := physical c17901 f17901 t17901 check17901
theorem check17902 : FifthStrict.CornerKernel.rawCheck f17902 t17902 c17902.box = true := check_of_batch batchCheckOK 8 rfl
theorem area17902 : StrictCut c17902 := physical c17902 f17902 t17902 check17902
theorem check17903 : FifthStrict.CornerKernel.rawCheck f17903 t17903 c17903.box = true := check_of_batch batchCheckOK 9 rfl
theorem area17903 : StrictCut c17903 := physical c17903 f17903 t17903 check17903
theorem check17909 : FifthStrict.CornerKernel.rawCheck f17909 t17909 c17909.box = true := check_of_batch batchCheckOK 10 rfl
theorem area17909 : StrictCut c17909 := physical c17909 f17909 t17909 check17909
theorem check17910 : FifthStrict.CornerKernel.rawCheck f17910 t17910 c17910.box = true := check_of_batch batchCheckOK 11 rfl
theorem area17910 : StrictCut c17910 := physical c17910 f17910 t17910 check17910
theorem check17944 : FifthStrict.CornerKernel.rawCheck f17944 t17944 c17944.box = true := check_of_batch batchCheckOK 12 rfl
theorem area17944 : StrictCut c17944 := physical c17944 f17944 t17944 check17944
theorem check17945 : FifthStrict.CornerKernel.rawCheck f17945 t17945 c17945.box = true := check_of_batch batchCheckOK 13 rfl
theorem area17945 : StrictCut c17945 := physical c17945 f17945 t17945 check17945
theorem check17953 : FifthStrict.CornerKernel.rawCheck f17953 t17953 c17953.box = true := check_of_batch batchCheckOK 14 rfl
theorem area17953 : StrictCut c17953 := physical c17953 f17953 t17953 check17953
theorem check17970 : FifthStrict.CornerKernel.rawCheck f17970 t17970 c17970.box = true := check_of_batch batchCheckOK 15 rfl
theorem area17970 : StrictCut c17970 := physical c17970 f17970 t17970 check17970
theorem check17975 : FifthStrict.CornerKernel.rawCheck f17975 t17975 c17975.box = true := check_of_batch batchCheckOK 16 rfl
theorem area17975 : StrictCut c17975 := physical c17975 f17975 t17975 check17975
theorem check17978 : FifthStrict.CornerKernel.rawCheck f17978 t17978 c17978.box = true := check_of_batch batchCheckOK 17 rfl
theorem area17978 : StrictCut c17978 := physical c17978 f17978 t17978 check17978
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17821
  · exact area17832
  · exact area17834
  · exact area17839
  · exact area17896
  · exact area17897
  · exact area17899
  · exact area17901
  · exact area17902
  · exact area17903
  · exact area17909
  · exact area17910
  · exact area17944
  · exact area17945
  · exact area17953
  · exact area17970
  · exact area17975
  · exact area17978
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0295
