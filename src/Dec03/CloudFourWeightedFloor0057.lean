import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0057
def c8298 : Cut := ⟨8298,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8298 : AnnotatedLeaf := [⟨⟨41886940126918233,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30170653911009702,[2, 7, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t8298 : CornerProof.Search := .done
def c8299 : Cut := ⟨8299,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8299 : AnnotatedLeaf := [⟨⟨27438299840957691,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44619294196970244,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t8299 : CornerProof.Search := .done
def c8314 : Cut := ⟨8314,[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]⟩
def f8314 : AnnotatedLeaf := [⟨⟨12967959842898191,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨59089634195029744,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t8314 : CornerProof.Search := .done
def c8323 : Cut := ⟨8323,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]⟩
def f8323 : AnnotatedLeaf := [⟨⟨30363312498749059,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨41694281539178876,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t8323 : CornerProof.Search := .done
def c8351 : Cut := ⟨8351,[(61310060517579817,62489100142917890),(314803579965265592,316572139403272702),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8351 : AnnotatedLeaf := [⟨⟨40071889749377775,[0, 9, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31985704288550160,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t8351 : CornerProof.Search := .done
def c8360 : Cut := ⟨8360,[(61310060517579817,62489100142917890),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8360 : AnnotatedLeaf := [⟨⟨27989536400122574,[0, 9, 2, 7, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨44068057637805361,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t8360 : CornerProof.Search := .done
def c8414 : Cut := ⟨8414,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f8414 : AnnotatedLeaf := [⟨⟨11919644779901768,[9, 6, 2, 1, 8, 5, 12, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨60137949258026167,[4, 0, 9, 6, 2, 7, 1, 5]⟩,(.rotate 3 .terminal)⟩]
def t8414 : CornerProof.Search := .done
def c8421 : Cut := ⟨8421,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,-133529927511684)]⟩
def f8421 : AnnotatedLeaf := [⟨⟨37074917784106747,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨34982676253821188,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩]
def t8421 : CornerProof.Search := .done
def c8427 : Cut := ⟨8427,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,-786693106364720)]⟩
def f8427 : AnnotatedLeaf := [⟨⟨37074917784106747,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨34982676253821188,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩]
def t8427 : CornerProof.Search := .done
def c8431 : Cut := ⟨8431,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,-88862866119453)]⟩
def f8431 : AnnotatedLeaf := [⟨⟨31885591358503941,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨40172002679423994,[9, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩]
def t8431 : CornerProof.Search := .done
def c8438 : Cut := ⟨8438,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f8438 : AnnotatedLeaf := [⟨⟨44527883734613579,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27529710303314356,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t8438 : CornerProof.Search := .done
def c8442 : Cut := ⟨8442,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-9149062643003164,-8879972565267777),(-16318180760227671,-13598483966856393),(-11032693187150874,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f8442 : AnnotatedLeaf := [⟨⟨2176121181431726,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨69881472856496209,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8442 : CornerProof.Search := .done
def c8443 : Cut := ⟨8443,[(73100456770960552,75458536021636699),(345532300200639129,345753370130390018),(3537118876014220,5305678314021330),(-17678029156913310,-16318180760227671),(-8341792409797002,-8072702332061615),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]⟩
def f8443 : AnnotatedLeaf := [⟨⟨21837013953286963,[4, 0, 9, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨50220580084640972,[9, 6, 2, 7, 1, 3, 5, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t8443 : CornerProof.Search := .done
def c8453 : Cut := ⟨8453,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f8453 : AnnotatedLeaf := [⟨⟨69678873995716914,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2378720042211021,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩]
def t8453 : CornerProof.Search := .done
def c8459 : Cut := ⟨8459,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f8459 : AnnotatedLeaf := [⟨⟨17313682002307527,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨54743912035620408,[6, 2, 7, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t8459 : CornerProof.Search := .done
def c8463 : Cut := ⟨8463,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-44560416153054)]⟩
def f8463 : AnnotatedLeaf := [⟨⟨15338713197512379,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨56718880840415556,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩]
def t8463 : CornerProof.Search := .done
def c8465 : Cut := ⟨8465,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8465 : AnnotatedLeaf := [⟨⟨22174005991554517,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨49883588046373418,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩]
def t8465 : CornerProof.Search := .done
def c8466 : Cut := ⟨8466,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f8466 : AnnotatedLeaf := [⟨⟨62336983313210073,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9720610724717862,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8466 : CornerProof.Search := .done
def cuts : List Cut := [c8298,c8299,c8314,c8323,c8351,c8360,c8414,c8421,c8427,c8431,c8438,c8442,c8443,c8453,c8459,c8463,c8465,c8466]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8298,t8298,c8298.box),(f8299,t8299,c8299.box),(f8314,t8314,c8314.box),(f8323,t8323,c8323.box),(f8351,t8351,c8351.box),(f8360,t8360,c8360.box),(f8414,t8414,c8414.box),(f8421,t8421,c8421.box),(f8427,t8427,c8427.box),(f8431,t8431,c8431.box),(f8438,t8438,c8438.box),(f8442,t8442,c8442.box),(f8443,t8443,c8443.box),(f8453,t8453,c8453.box),(f8459,t8459,c8459.box),(f8463,t8463,c8463.box),(f8465,t8465,c8465.box),(f8466,t8466,c8466.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8298 : FifthStrict.CornerKernel.rawCheck f8298 t8298 c8298.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8298 : StrictCut c8298 := physical c8298 f8298 t8298 check8298
theorem check8299 : FifthStrict.CornerKernel.rawCheck f8299 t8299 c8299.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8299 : StrictCut c8299 := physical c8299 f8299 t8299 check8299
theorem check8314 : FifthStrict.CornerKernel.rawCheck f8314 t8314 c8314.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8314 : StrictCut c8314 := physical c8314 f8314 t8314 check8314
theorem check8323 : FifthStrict.CornerKernel.rawCheck f8323 t8323 c8323.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8323 : StrictCut c8323 := physical c8323 f8323 t8323 check8323
theorem check8351 : FifthStrict.CornerKernel.rawCheck f8351 t8351 c8351.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8351 : StrictCut c8351 := physical c8351 f8351 t8351 check8351
theorem check8360 : FifthStrict.CornerKernel.rawCheck f8360 t8360 c8360.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8360 : StrictCut c8360 := physical c8360 f8360 t8360 check8360
theorem check8414 : FifthStrict.CornerKernel.rawCheck f8414 t8414 c8414.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8414 : StrictCut c8414 := physical c8414 f8414 t8414 check8414
theorem check8421 : FifthStrict.CornerKernel.rawCheck f8421 t8421 c8421.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8421 : StrictCut c8421 := physical c8421 f8421 t8421 check8421
theorem check8427 : FifthStrict.CornerKernel.rawCheck f8427 t8427 c8427.box = true := check_of_batch batchCheckOK 8 rfl
theorem area8427 : StrictCut c8427 := physical c8427 f8427 t8427 check8427
theorem check8431 : FifthStrict.CornerKernel.rawCheck f8431 t8431 c8431.box = true := check_of_batch batchCheckOK 9 rfl
theorem area8431 : StrictCut c8431 := physical c8431 f8431 t8431 check8431
theorem check8438 : FifthStrict.CornerKernel.rawCheck f8438 t8438 c8438.box = true := check_of_batch batchCheckOK 10 rfl
theorem area8438 : StrictCut c8438 := physical c8438 f8438 t8438 check8438
theorem check8442 : FifthStrict.CornerKernel.rawCheck f8442 t8442 c8442.box = true := check_of_batch batchCheckOK 11 rfl
theorem area8442 : StrictCut c8442 := physical c8442 f8442 t8442 check8442
theorem check8443 : FifthStrict.CornerKernel.rawCheck f8443 t8443 c8443.box = true := check_of_batch batchCheckOK 12 rfl
theorem area8443 : StrictCut c8443 := physical c8443 f8443 t8443 check8443
theorem check8453 : FifthStrict.CornerKernel.rawCheck f8453 t8453 c8453.box = true := check_of_batch batchCheckOK 13 rfl
theorem area8453 : StrictCut c8453 := physical c8453 f8453 t8453 check8453
theorem check8459 : FifthStrict.CornerKernel.rawCheck f8459 t8459 c8459.box = true := check_of_batch batchCheckOK 14 rfl
theorem area8459 : StrictCut c8459 := physical c8459 f8459 t8459 check8459
theorem check8463 : FifthStrict.CornerKernel.rawCheck f8463 t8463 c8463.box = true := check_of_batch batchCheckOK 15 rfl
theorem area8463 : StrictCut c8463 := physical c8463 f8463 t8463 check8463
theorem check8465 : FifthStrict.CornerKernel.rawCheck f8465 t8465 c8465.box = true := check_of_batch batchCheckOK 16 rfl
theorem area8465 : StrictCut c8465 := physical c8465 f8465 t8465 check8465
theorem check8466 : FifthStrict.CornerKernel.rawCheck f8466 t8466 c8466.box = true := check_of_batch batchCheckOK 17 rfl
theorem area8466 : StrictCut c8466 := physical c8466 f8466 t8466 check8466
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8298
  · exact area8299
  · exact area8314
  · exact area8323
  · exact area8351
  · exact area8360
  · exact area8414
  · exact area8421
  · exact area8427
  · exact area8431
  · exact area8438
  · exact area8442
  · exact area8443
  · exact area8453
  · exact area8459
  · exact area8463
  · exact area8465
  · exact area8466
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0057
