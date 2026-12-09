import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0287
def c16567 : Cut := ⟨16567,[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-2719696793371279,0),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f16567 : AnnotatedLeaf := [⟨⟨22621568029972668,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20633362317210346,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28802663690744920,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t16567 : CornerProof.Search := .done
def c16640 : Cut := ⟨16640,[(61310060517579817,62489100142917890),(311266461089251372,318340698841279812),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,9518938776799473),(-11839963420357035,-9687242798473938),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def f16640 : AnnotatedLeaf := [⟨⟨17418523351674515,[0, 2, 10, 3, 4, 12]⟩,.terminal⟩,⟨⟨13245742804663126,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41393327881590294,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t16640 : CornerProof.Search := .done
def c16651 : Cut := ⟨16651,[(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f16651 : AnnotatedLeaf := [⟨⟨4066376916948065,[0, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24226937798449378,[0, 9, 2, 7, 10, 3, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨43764279322530492,[0, 6, 2, 7, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t16651 : CornerProof.Search := .done
def c16673 : Cut := ⟨16673,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]⟩
def f16673 : AnnotatedLeaf := [⟨⟨27588401906645786,[0, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19624609159559146,[0, 9, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24844582971723002,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t16673 : CornerProof.Search := .done
def c16688 : Cut := ⟨16688,[(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f16688 : AnnotatedLeaf := [⟨⟨24255431268884851,[2, 1, 3, 5, 11, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21086317599398178,[4, 0, 6, 2, 1, 9]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26715845169644906,[0, 6, 2, 12, 1, 4]⟩,.terminal⟩]
def t16688 : CornerProof.Search := .done
def c16725 : Cut := ⟨16725,[(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f16725 : AnnotatedLeaf := [⟨⟨24747276637751549,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10698641459008036,[2, 7, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨36611675941168349,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t16725 : CornerProof.Search := .done
def c16726 : Cut := ⟨16726,[(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16726 : AnnotatedLeaf := [⟨⟨24108575057733955,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12841571687646794,[2, 7, 10, 1, 11, 8, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨35107447292547186,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t16726 : CornerProof.Search := .done
def c16757 : Cut := ⟨16757,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f16757 : AnnotatedLeaf := [⟨⟨5261635212413550,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨40465039585328412,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26330919240185973,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩]
def t16757 : CornerProof.Search := .done
def c16801 : Cut := ⟨16801,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f16801 : AnnotatedLeaf := [⟨⟨8147851052768581,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨34707880583732283,[0, 6, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨29201862401427071,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t16801 : CornerProof.Search := .done
def c16803 : Cut := ⟨16803,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f16803 : AnnotatedLeaf := [⟨⟨15603050989260320,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13841343553311154,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨42613199495356461,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal)))⟩]
def t16803 : CornerProof.Search := .done
def c16805 : Cut := ⟨16805,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f16805 : AnnotatedLeaf := [⟨⟨8147851052768581,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨34707880583732283,[0, 6, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨29201862401427071,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t16805 : CornerProof.Search := .done
def c16806 : Cut := ⟨16806,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f16806 : AnnotatedLeaf := [⟨⟨8147851052768581,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨34707880583732283,[0, 6, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨29201862401427071,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩]
def t16806 : CornerProof.Search := .done
def c16823 : Cut := ⟨16823,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f16823 : AnnotatedLeaf := [⟨⟨38949722786194286,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13754101564553333,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨19353769687180315,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t16823 : CornerProof.Search := .done
def c16864 : Cut := ⟨16864,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]⟩
def f16864 : AnnotatedLeaf := [⟨⟨58568820496182863,[4, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9519689004439799,[12, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨3969084537305272,[0, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t16864 : CornerProof.Search := .done
def c16889 : Cut := ⟨16889,[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5919981710178518),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f16889 : AnnotatedLeaf := [⟨⟨30486203050443449,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16874538092312857,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨24696852895171628,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16889 : CornerProof.Search := .done
def c16891 : Cut := ⟨16891,[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16891 : AnnotatedLeaf := [⟨⟨15169852927240740,[0, 9, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29689037309534038,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27198703801153156,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t16891 : CornerProof.Search := .done
def c16930 : Cut := ⟨16930,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16930 : AnnotatedLeaf := [⟨⟨44263111059682569,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14976404444155540,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨12818078534089826,[2, 10, 1, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t16930 : CornerProof.Search := .done
def c16934 : Cut := ⟨16934,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,10611356628042660),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-5439393586742557,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,0)]⟩
def f16934 : AnnotatedLeaf := [⟨⟨35767318817232371,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1543545217483296,[0, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨34746730003212268,[0, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16934 : CornerProof.Search := .done
def cuts : List Cut := [c16567,c16640,c16651,c16673,c16688,c16725,c16726,c16757,c16801,c16803,c16805,c16806,c16823,c16864,c16889,c16891,c16930,c16934]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16567,t16567,c16567.box),(f16640,t16640,c16640.box),(f16651,t16651,c16651.box),(f16673,t16673,c16673.box),(f16688,t16688,c16688.box),(f16725,t16725,c16725.box),(f16726,t16726,c16726.box),(f16757,t16757,c16757.box),(f16801,t16801,c16801.box),(f16803,t16803,c16803.box),(f16805,t16805,c16805.box),(f16806,t16806,c16806.box),(f16823,t16823,c16823.box),(f16864,t16864,c16864.box),(f16889,t16889,c16889.box),(f16891,t16891,c16891.box),(f16930,t16930,c16930.box),(f16934,t16934,c16934.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16567 : FifthStrict.CornerKernel.rawCheck f16567 t16567 c16567.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16567 : StrictCut c16567 := physical c16567 f16567 t16567 check16567
theorem check16640 : FifthStrict.CornerKernel.rawCheck f16640 t16640 c16640.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16640 : StrictCut c16640 := physical c16640 f16640 t16640 check16640
theorem check16651 : FifthStrict.CornerKernel.rawCheck f16651 t16651 c16651.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16651 : StrictCut c16651 := physical c16651 f16651 t16651 check16651
theorem check16673 : FifthStrict.CornerKernel.rawCheck f16673 t16673 c16673.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16673 : StrictCut c16673 := physical c16673 f16673 t16673 check16673
theorem check16688 : FifthStrict.CornerKernel.rawCheck f16688 t16688 c16688.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16688 : StrictCut c16688 := physical c16688 f16688 t16688 check16688
theorem check16725 : FifthStrict.CornerKernel.rawCheck f16725 t16725 c16725.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16725 : StrictCut c16725 := physical c16725 f16725 t16725 check16725
theorem check16726 : FifthStrict.CornerKernel.rawCheck f16726 t16726 c16726.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16726 : StrictCut c16726 := physical c16726 f16726 t16726 check16726
theorem check16757 : FifthStrict.CornerKernel.rawCheck f16757 t16757 c16757.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16757 : StrictCut c16757 := physical c16757 f16757 t16757 check16757
theorem check16801 : FifthStrict.CornerKernel.rawCheck f16801 t16801 c16801.box = true := check_of_batch batchCheckOK 8 rfl
theorem area16801 : StrictCut c16801 := physical c16801 f16801 t16801 check16801
theorem check16803 : FifthStrict.CornerKernel.rawCheck f16803 t16803 c16803.box = true := check_of_batch batchCheckOK 9 rfl
theorem area16803 : StrictCut c16803 := physical c16803 f16803 t16803 check16803
theorem check16805 : FifthStrict.CornerKernel.rawCheck f16805 t16805 c16805.box = true := check_of_batch batchCheckOK 10 rfl
theorem area16805 : StrictCut c16805 := physical c16805 f16805 t16805 check16805
theorem check16806 : FifthStrict.CornerKernel.rawCheck f16806 t16806 c16806.box = true := check_of_batch batchCheckOK 11 rfl
theorem area16806 : StrictCut c16806 := physical c16806 f16806 t16806 check16806
theorem check16823 : FifthStrict.CornerKernel.rawCheck f16823 t16823 c16823.box = true := check_of_batch batchCheckOK 12 rfl
theorem area16823 : StrictCut c16823 := physical c16823 f16823 t16823 check16823
theorem check16864 : FifthStrict.CornerKernel.rawCheck f16864 t16864 c16864.box = true := check_of_batch batchCheckOK 13 rfl
theorem area16864 : StrictCut c16864 := physical c16864 f16864 t16864 check16864
theorem check16889 : FifthStrict.CornerKernel.rawCheck f16889 t16889 c16889.box = true := check_of_batch batchCheckOK 14 rfl
theorem area16889 : StrictCut c16889 := physical c16889 f16889 t16889 check16889
theorem check16891 : FifthStrict.CornerKernel.rawCheck f16891 t16891 c16891.box = true := check_of_batch batchCheckOK 15 rfl
theorem area16891 : StrictCut c16891 := physical c16891 f16891 t16891 check16891
theorem check16930 : FifthStrict.CornerKernel.rawCheck f16930 t16930 c16930.box = true := check_of_batch batchCheckOK 16 rfl
theorem area16930 : StrictCut c16930 := physical c16930 f16930 t16930 check16930
theorem check16934 : FifthStrict.CornerKernel.rawCheck f16934 t16934 c16934.box = true := check_of_batch batchCheckOK 17 rfl
theorem area16934 : StrictCut c16934 := physical c16934 f16934 t16934 check16934
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16567
  · exact area16640
  · exact area16651
  · exact area16673
  · exact area16688
  · exact area16725
  · exact area16726
  · exact area16757
  · exact area16801
  · exact area16803
  · exact area16805
  · exact area16806
  · exact area16823
  · exact area16864
  · exact area16889
  · exact area16891
  · exact area16930
  · exact area16934
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0287
