import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0299
def c18457 : Cut := ⟨18457,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f18457 : AnnotatedLeaf := [⟨⟨11376802281923958,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7102910446900954,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨53577881309103023,[0, 9, 6, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t18457 : CornerProof.Search := .done
def c18459 : Cut := ⟨18459,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f18459 : AnnotatedLeaf := [⟨⟨28494249017260213,[0, 9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26248200266516369,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨17315144754151352,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def t18459 : CornerProof.Search := .done
def c18467 : Cut := ⟨18467,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f18467 : AnnotatedLeaf := [⟨⟨38122751430317403,[0, 6, 2, 7, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14057793338657763,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19877049268952769,[0, 9, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t18467 : CornerProof.Search := .done
def c18481 : Cut := ⟨18481,[(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f18481 : AnnotatedLeaf := [⟨⟨30625641340378273,[0, 7, 1, 4, 12]⟩,.terminal⟩,⟨⟨21380916260509456,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20051036437040206,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t18481 : CornerProof.Search := .done
def c18495 : Cut := ⟨18495,[(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13605127316738719,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18495 : AnnotatedLeaf := [⟨⟨40603247748621068,[0, 7, 8, 3, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9370644221611265,[0, 9, 7, 8, 3, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22083702067695601,[7, 10, 3, 1, 5, 0, 9, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t18495 : CornerProof.Search := .done
def c18497 : Cut := ⟨18497,[(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13591055909774992,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18497 : AnnotatedLeaf := [⟨⟨16454016458690973,[0, 9, 6, 7, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33199362850941200,[0, 9, 7, 10, 3, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22404214728295761,[0, 6, 7, 10, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t18497 : CornerProof.Search := .done
def c18501 : Cut := ⟨18501,[(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13591055909774992,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18501 : AnnotatedLeaf := [⟨⟨25533717902825107,[0, 9, 7, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨16164609742316592,[7, 2, 10, 11, 5, 0, 6]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨30359266392786235,[7, 3, 1, 5, 0, 9, 2]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t18501 : CornerProof.Search := .done
def c18509 : Cut := ⟨18509,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(0,1359848396685639),(-2690900777353873,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-929146646322061),(0,2719696793371278),(-4305441243766195,0)]⟩
def f18509 : AnnotatedLeaf := [⟨⟨13649614522376230,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4241748959935317,[0, 2, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨54166230555616388,[0, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t18509 : CornerProof.Search := .done
def c18522 : Cut := ⟨18522,[(62489100142917890,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f18522 : AnnotatedLeaf := [⟨⟨16454016458690973,[0, 9, 6, 7, 3, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨33199362850941200,[0, 9, 7, 10, 3, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22404214728295761,[0, 6, 7, 10, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t18522 : CornerProof.Search := .done
def c18526 : Cut := ⟨18526,[(64847179393594037,66026219018932111),(313919300246262037,314803579965265592),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(9178976677628063,9518938776799473),(-11301783264886261,-10225422953944712),(2719696793371278,4759469388399736),(-2152720621883098,-1076360310941549)]⟩
def f18526 : AnnotatedLeaf := [⟨⟨17826030951467585,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26952562698024562,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27279000388435787,[0, 9, 6, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18526 : CornerProof.Search := .done
def c18528 : Cut := ⟨18528,[(66026219018932111,70742377520284405),(321877817717294032,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f18528 : AnnotatedLeaf := [⟨⟨4644832799915210,[0, 9, 6, 7, 10, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨6458741208705356,[0, 9, 6, 7, 1, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨60954020029307368,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t18528 : CornerProof.Search := .done
def c18532 : Cut := ⟨18532,[(66026219018932111,70742377520284405),(321877817717294032,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f18532 : AnnotatedLeaf := [⟨⟨4644832799915210,[0, 9, 6, 7, 10, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨6458741208705356,[0, 9, 6, 7, 1, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨60954020029307368,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t18532 : CornerProof.Search := .done
def c18534 : Cut := ⟨18534,[(66026219018932111,70742377520284405),(321877817717294032,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18534 : AnnotatedLeaf := [⟨⟨36056789881038228,[0, 9, 6, 2, 7, 8, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15385308952466629,[0, 9, 2, 7, 10, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20615495204423078,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t18534 : CornerProof.Search := .done
def c18535 : Cut := ⟨18535,[(66026219018932111,70742377520284405),(321877817717294032,325414936593308252),(3537118876014220,7074237752028440),(16318180760227669,16658142859399078),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-15066242033349545,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18535 : AnnotatedLeaf := [⟨⟨18344164107816256,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18772163662374614,[0, 9, 6, 7, 10, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨34941266267737065,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18535 : CornerProof.Search := .done
def c18542 : Cut := ⟨18542,[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(19037877553598947,21757574346970226),(-11510016020713005,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]⟩
def f18542 : AnnotatedLeaf := [⟨⟨25098031244134783,[0, 6, 2, 10, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5589833053674339,[0, 9, 6, 7, 10, 3, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨41369729740118813,[2, 7, 3, 5, 0, 9, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩]
def t18542 : CornerProof.Search := .done
def c18543 : Cut := ⟨18543,[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(19037877553598947,21757574346970226),(-11510016020713005,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]⟩
def f18543 : AnnotatedLeaf := [⟨⟨25098031244134783,[0, 6, 2, 10, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5589833053674339,[0, 9, 6, 7, 10, 3, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨41369729740118813,[2, 7, 3, 5, 0, 9, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩]
def t18543 : CornerProof.Search := .done
def c18547 : Cut := ⟨18547,[(56593902016227524,61310060517579817),(311266461089251372,339563412097365133),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(2719696793371278,10878787173485113),(-12916323731298583,-5134356497357438),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18547 : AnnotatedLeaf := [⟨⟨584538624767857,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨46901633748391023,[2, 10, 1, 11, 4, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨24571421664769055,[0, 2, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩]
def t18547 : CornerProof.Search := .done
def c18550 : Cut := ⟨18550,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(13598483966856391,16318180760227669),(-8532197756570793,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18550 : AnnotatedLeaf := [⟨⟨17212273548778100,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11379414802053397,[0, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨43465905687096437,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t18550 : CornerProof.Search := .done
def cuts : List Cut := [c18457,c18459,c18467,c18481,c18495,c18497,c18501,c18509,c18522,c18526,c18528,c18532,c18534,c18535,c18542,c18543,c18547,c18550]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18457,t18457,c18457.box),(f18459,t18459,c18459.box),(f18467,t18467,c18467.box),(f18481,t18481,c18481.box),(f18495,t18495,c18495.box),(f18497,t18497,c18497.box),(f18501,t18501,c18501.box),(f18509,t18509,c18509.box),(f18522,t18522,c18522.box),(f18526,t18526,c18526.box),(f18528,t18528,c18528.box),(f18532,t18532,c18532.box),(f18534,t18534,c18534.box),(f18535,t18535,c18535.box),(f18542,t18542,c18542.box),(f18543,t18543,c18543.box),(f18547,t18547,c18547.box),(f18550,t18550,c18550.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18457 : FifthStrict.CornerKernel.rawCheck f18457 t18457 c18457.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18457 : StrictCut c18457 := physical c18457 f18457 t18457 check18457
theorem check18459 : FifthStrict.CornerKernel.rawCheck f18459 t18459 c18459.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18459 : StrictCut c18459 := physical c18459 f18459 t18459 check18459
theorem check18467 : FifthStrict.CornerKernel.rawCheck f18467 t18467 c18467.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18467 : StrictCut c18467 := physical c18467 f18467 t18467 check18467
theorem check18481 : FifthStrict.CornerKernel.rawCheck f18481 t18481 c18481.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18481 : StrictCut c18481 := physical c18481 f18481 t18481 check18481
theorem check18495 : FifthStrict.CornerKernel.rawCheck f18495 t18495 c18495.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18495 : StrictCut c18495 := physical c18495 f18495 t18495 check18495
theorem check18497 : FifthStrict.CornerKernel.rawCheck f18497 t18497 c18497.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18497 : StrictCut c18497 := physical c18497 f18497 t18497 check18497
theorem check18501 : FifthStrict.CornerKernel.rawCheck f18501 t18501 c18501.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18501 : StrictCut c18501 := physical c18501 f18501 t18501 check18501
theorem check18509 : FifthStrict.CornerKernel.rawCheck f18509 t18509 c18509.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18509 : StrictCut c18509 := physical c18509 f18509 t18509 check18509
theorem check18522 : FifthStrict.CornerKernel.rawCheck f18522 t18522 c18522.box = true := check_of_batch batchCheckOK 8 rfl
theorem area18522 : StrictCut c18522 := physical c18522 f18522 t18522 check18522
theorem check18526 : FifthStrict.CornerKernel.rawCheck f18526 t18526 c18526.box = true := check_of_batch batchCheckOK 9 rfl
theorem area18526 : StrictCut c18526 := physical c18526 f18526 t18526 check18526
theorem check18528 : FifthStrict.CornerKernel.rawCheck f18528 t18528 c18528.box = true := check_of_batch batchCheckOK 10 rfl
theorem area18528 : StrictCut c18528 := physical c18528 f18528 t18528 check18528
theorem check18532 : FifthStrict.CornerKernel.rawCheck f18532 t18532 c18532.box = true := check_of_batch batchCheckOK 11 rfl
theorem area18532 : StrictCut c18532 := physical c18532 f18532 t18532 check18532
theorem check18534 : FifthStrict.CornerKernel.rawCheck f18534 t18534 c18534.box = true := check_of_batch batchCheckOK 12 rfl
theorem area18534 : StrictCut c18534 := physical c18534 f18534 t18534 check18534
theorem check18535 : FifthStrict.CornerKernel.rawCheck f18535 t18535 c18535.box = true := check_of_batch batchCheckOK 13 rfl
theorem area18535 : StrictCut c18535 := physical c18535 f18535 t18535 check18535
theorem check18542 : FifthStrict.CornerKernel.rawCheck f18542 t18542 c18542.box = true := check_of_batch batchCheckOK 14 rfl
theorem area18542 : StrictCut c18542 := physical c18542 f18542 t18542 check18542
theorem check18543 : FifthStrict.CornerKernel.rawCheck f18543 t18543 c18543.box = true := check_of_batch batchCheckOK 15 rfl
theorem area18543 : StrictCut c18543 := physical c18543 f18543 t18543 check18543
theorem check18547 : FifthStrict.CornerKernel.rawCheck f18547 t18547 c18547.box = true := check_of_batch batchCheckOK 16 rfl
theorem area18547 : StrictCut c18547 := physical c18547 f18547 t18547 check18547
theorem check18550 : FifthStrict.CornerKernel.rawCheck f18550 t18550 c18550.box = true := check_of_batch batchCheckOK 17 rfl
theorem area18550 : StrictCut c18550 := physical c18550 f18550 t18550 check18550
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18457
  · exact area18459
  · exact area18467
  · exact area18481
  · exact area18495
  · exact area18497
  · exact area18501
  · exact area18509
  · exact area18522
  · exact area18526
  · exact area18528
  · exact area18532
  · exact area18534
  · exact area18535
  · exact area18542
  · exact area18543
  · exact area18547
  · exact area18550
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0299
