import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0030
def c2443 : Cut := ⟨2443,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f2443 : AnnotatedLeaf := [⟨⟨9151983425519895,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨62905610612408040,[2, 10, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t2443 : CornerProof.Search := .done
def c2449 : Cut := ⟨2449,[(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4574531321501583),(0,679924198342819),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f2449 : AnnotatedLeaf := [⟨⟨10164484062839617,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨61893109975088318,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t2449 : CornerProof.Search := .done
def c2477 : Cut := ⟨2477,[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,6458161865649291)]⟩
def f2477 : AnnotatedLeaf := [⟨⟨3860286073104098,[2, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨68197307964823837,[2, 5, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t2477 : CornerProof.Search := .done
def c2502 : Cut := ⟨2502,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(28436088335187,2152720621883097)]⟩
def f2502 : AnnotatedLeaf := [⟨⟨35736419944448155,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨36321174093479780,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t2502 : CornerProof.Search := .done
def c2504 : Cut := ⟨2504,[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,14148475504056880),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f2504 : AnnotatedLeaf := [⟨⟨5709240341272936,[0, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨66348353696654999,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t2504 : CornerProof.Search := .done
def c2505 : Cut := ⟨2505,[(3537118876014219,4716158501352293),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]⟩
def f2505 : AnnotatedLeaf := [⟨⟨26283430619583999,[4, 12, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨45774163418343936,[4, 7, 12, 0, 9, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t2505 : CornerProof.Search := .done
def c2508 : Cut := ⟨2508,[(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,10611356628042660),(0,679924198342819),(6996342021120065,7534522176590839),(-3399620991714099,-2719696793371279),(8610882487532388,9149062643003162),(-2719696793371279,0),(1076360310941548,3229080932824645)]⟩
def f2508 : AnnotatedLeaf := [⟨⟨34820773360426693,[0, 9, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨37236820677501242,[0, 2, 5, 3, 10, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t2508 : CornerProof.Search := .done
def c2513 : Cut := ⟨2513,[(0,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,17685594380071100),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f2513 : AnnotatedLeaf := [⟨⟨53415281042313429,[0, 9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨18642312995614506,[9, 1, 6, 4, 7, 12, 0]⟩,.terminal⟩]
def t2513 : CornerProof.Search := .done
def c2517 : Cut := ⟨2517,[(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]⟩
def f2517 : AnnotatedLeaf := [⟨⟨51954297182293376,[0, 9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20103296855634559,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t2517 : CornerProof.Search := .done
def c2532 : Cut := ⟨2532,[(63668139768255964,66026219018932111),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f2532 : AnnotatedLeaf := [⟨⟨25850800788147952,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨46206793249779983,[0, 9, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t2532 : CornerProof.Search := .done
def c2541 : Cut := ⟨2541,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8476337448664694,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f2541 : AnnotatedLeaf := [⟨⟨7371757690544433,[0, 9, 8, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨64685836347383502,[0, 9, 8, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t2541 : CornerProof.Search := .done
def c2551 : Cut := ⟨2551,[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12802216928259822),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]⟩
def f2551 : AnnotatedLeaf := [⟨⟨17589987783394684,[0, 2, 10, 3, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨54467606254533251,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t2551 : CornerProof.Search := .done
def c2565 : Cut := ⟨2565,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-2719696793371279,0),(-4305441243766195,-2155027906044191),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f2565 : AnnotatedLeaf := [⟨⟨39750473464464678,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32307120573463257,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t2565 : CornerProof.Search := .done
def c2580 : Cut := ⟨2580,[(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f2580 : AnnotatedLeaf := [⟨⟨53107517365627510,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18950076672300425,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2580 : CornerProof.Search := .done
def c2647 : Cut := ⟨2647,[(62489100142917890,63668139768255964),(311266461089251372,314803579965265592),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-14744967485723920,-12916323731298583),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f2647 : AnnotatedLeaf := [⟨⟨2887285030935365,[0, 9, 2, 8, 3, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨69170309006992570,[0, 9, 6, 7, 3, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2647 : CornerProof.Search := .done
def c2676 : Cut := ⟨2676,[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-4305441243766195,-2519241573957017),(-5439393586742557,-2719696793371279),(-2116713442142345,0)]⟩
def f2676 : AnnotatedLeaf := [⟨⟨50818553919874795,[0, 2, 12, 1, 8, 5, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21239040118053140,[0, 2, 12, 1, 5, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t2676 : CornerProof.Search := .done
def c2687 : Cut := ⟨2687,[(61310060517579817,63668139768255964),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f2687 : AnnotatedLeaf := [⟨⟨20325340314049801,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨51732253723878134,[4, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩]
def t2687 : CornerProof.Search := .done
def c2731 : Cut := ⟨2731,[(70742377520284405,71921417145622478),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-12918559768513574,-12578597669342164),(-9687242798473938,-9149062643003164),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f2731 : AnnotatedLeaf := [⟨⟨33217005720495823,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨38840588317432112,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩]
def t2731 : CornerProof.Search := .done
def cuts : List Cut := [c2443,c2449,c2477,c2502,c2504,c2505,c2508,c2513,c2517,c2532,c2541,c2551,c2565,c2580,c2647,c2676,c2687,c2731]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2443,t2443,c2443.box),(f2449,t2449,c2449.box),(f2477,t2477,c2477.box),(f2502,t2502,c2502.box),(f2504,t2504,c2504.box),(f2505,t2505,c2505.box),(f2508,t2508,c2508.box),(f2513,t2513,c2513.box),(f2517,t2517,c2517.box),(f2532,t2532,c2532.box),(f2541,t2541,c2541.box),(f2551,t2551,c2551.box),(f2565,t2565,c2565.box),(f2580,t2580,c2580.box),(f2647,t2647,c2647.box),(f2676,t2676,c2676.box),(f2687,t2687,c2687.box),(f2731,t2731,c2731.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2443 : FifthStrict.CornerKernel.rawCheck f2443 t2443 c2443.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2443 : StrictCut c2443 := physical c2443 f2443 t2443 check2443
theorem check2449 : FifthStrict.CornerKernel.rawCheck f2449 t2449 c2449.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2449 : StrictCut c2449 := physical c2449 f2449 t2449 check2449
theorem check2477 : FifthStrict.CornerKernel.rawCheck f2477 t2477 c2477.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2477 : StrictCut c2477 := physical c2477 f2477 t2477 check2477
theorem check2502 : FifthStrict.CornerKernel.rawCheck f2502 t2502 c2502.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2502 : StrictCut c2502 := physical c2502 f2502 t2502 check2502
theorem check2504 : FifthStrict.CornerKernel.rawCheck f2504 t2504 c2504.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2504 : StrictCut c2504 := physical c2504 f2504 t2504 check2504
theorem check2505 : FifthStrict.CornerKernel.rawCheck f2505 t2505 c2505.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2505 : StrictCut c2505 := physical c2505 f2505 t2505 check2505
theorem check2508 : FifthStrict.CornerKernel.rawCheck f2508 t2508 c2508.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2508 : StrictCut c2508 := physical c2508 f2508 t2508 check2508
theorem check2513 : FifthStrict.CornerKernel.rawCheck f2513 t2513 c2513.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2513 : StrictCut c2513 := physical c2513 f2513 t2513 check2513
theorem check2517 : FifthStrict.CornerKernel.rawCheck f2517 t2517 c2517.box = true := check_of_batch batchCheckOK 8 rfl
theorem area2517 : StrictCut c2517 := physical c2517 f2517 t2517 check2517
theorem check2532 : FifthStrict.CornerKernel.rawCheck f2532 t2532 c2532.box = true := check_of_batch batchCheckOK 9 rfl
theorem area2532 : StrictCut c2532 := physical c2532 f2532 t2532 check2532
theorem check2541 : FifthStrict.CornerKernel.rawCheck f2541 t2541 c2541.box = true := check_of_batch batchCheckOK 10 rfl
theorem area2541 : StrictCut c2541 := physical c2541 f2541 t2541 check2541
theorem check2551 : FifthStrict.CornerKernel.rawCheck f2551 t2551 c2551.box = true := check_of_batch batchCheckOK 11 rfl
theorem area2551 : StrictCut c2551 := physical c2551 f2551 t2551 check2551
theorem check2565 : FifthStrict.CornerKernel.rawCheck f2565 t2565 c2565.box = true := check_of_batch batchCheckOK 12 rfl
theorem area2565 : StrictCut c2565 := physical c2565 f2565 t2565 check2565
theorem check2580 : FifthStrict.CornerKernel.rawCheck f2580 t2580 c2580.box = true := check_of_batch batchCheckOK 13 rfl
theorem area2580 : StrictCut c2580 := physical c2580 f2580 t2580 check2580
theorem check2647 : FifthStrict.CornerKernel.rawCheck f2647 t2647 c2647.box = true := check_of_batch batchCheckOK 14 rfl
theorem area2647 : StrictCut c2647 := physical c2647 f2647 t2647 check2647
theorem check2676 : FifthStrict.CornerKernel.rawCheck f2676 t2676 c2676.box = true := check_of_batch batchCheckOK 15 rfl
theorem area2676 : StrictCut c2676 := physical c2676 f2676 t2676 check2676
theorem check2687 : FifthStrict.CornerKernel.rawCheck f2687 t2687 c2687.box = true := check_of_batch batchCheckOK 16 rfl
theorem area2687 : StrictCut c2687 := physical c2687 f2687 t2687 check2687
theorem check2731 : FifthStrict.CornerKernel.rawCheck f2731 t2731 c2731.box = true := check_of_batch batchCheckOK 17 rfl
theorem area2731 : StrictCut c2731 := physical c2731 f2731 t2731 check2731
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2443
  · exact area2449
  · exact area2477
  · exact area2502
  · exact area2504
  · exact area2505
  · exact area2508
  · exact area2513
  · exact area2517
  · exact area2532
  · exact area2541
  · exact area2551
  · exact area2565
  · exact area2580
  · exact area2647
  · exact area2676
  · exact area2687
  · exact area2731
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0030
