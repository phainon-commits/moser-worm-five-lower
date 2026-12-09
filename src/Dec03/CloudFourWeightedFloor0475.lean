import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0475
def c12612 : Cut := ⟨12612,[(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3767261088295421),(-4759469388399738,-4079545190056918),(-4305441243766195,-3421423548014146),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f12612 : AnnotatedLeaf := [⟨⟨32304732873027217,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17677432484005877,[2, 1, 11, 5, 0]⟩,.terminal⟩,⟨⟨15720317317227912,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6355111363666928,[2, 7, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t12612 : CornerProof.Search := .done
def c12622 : Cut := ⟨12622,[(58951981266903670,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647),(-4079545190056918,-3399620991714099),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f12622 : AnnotatedLeaf := [⟨⟨15800712895844038,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6832294614837113,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8688054504734291,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨40736532022512491,[0, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t12622 : CornerProof.Search := .done
def c12640 : Cut := ⟨12640,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6932744709198131,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-8476337448664696),(0,1359848396685639),(-3043126943922548,-2152720621883098)]⟩
def f12640 : AnnotatedLeaf := [⟨⟨2955265606302627,[0, 9, 2, 10, 1, 3, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24179420643040165,[0, 9, 2, 10, 1, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2153069020350270,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42769838768234872,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t12640 : CornerProof.Search := .done
def c12673 : Cut := ⟨12673,[(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f12673 : AnnotatedLeaf := [⟨⟨24075196827254082,[0, 9, 7, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3256099720342701,[0, 7, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19867265288834299,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24859032201496852,[0, 2, 3, 5, 12]⟩,.terminal⟩]
def t12673 : CornerProof.Search := .done
def c12674 : Cut := ⟨12674,[(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f12674 : AnnotatedLeaf := [⟨⟨33954455964131716,[0, 9, 2, 10, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨11115445857526285,[2, 10, 3, 5, 0]⟩,.terminal⟩,⟨⟨25872452077543716,[7, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨1115240138726217,[0, 9, 7, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t12674 : CornerProof.Search := .done
def c12678 : Cut := ⟨12678,[(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f12678 : AnnotatedLeaf := [⟨⟨24075196827254082,[0, 9, 7, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3256099720342701,[0, 7, 10, 3, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19867265288834299,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24859032201496852,[0, 2, 3, 5, 12]⟩,.terminal⟩]
def t12678 : CornerProof.Search := .done
def c12679 : Cut := ⟨12679,[(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]⟩
def f12679 : AnnotatedLeaf := [⟨⟨24075196827254082,[0, 9, 7, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3256099720342701,[0, 7, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19867265288834299,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24859032201496852,[0, 2, 3, 5, 12]⟩,.terminal⟩]
def t12679 : CornerProof.Search := .done
def c12682 : Cut := ⟨12682,[(56593902016227524,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16998104958570488,17168086008156193),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4268333744564483,-2152720621883098)]⟩
def f12682 : AnnotatedLeaf := [⟨⟨24075196827254082,[0, 9, 7, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3256099720342701,[0, 7, 10, 3, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19867265288834299,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24859032201496852,[0, 2, 3, 5, 12]⟩,.terminal⟩]
def t12682 : CornerProof.Search := .done
def c12706 : Cut := ⟨12706,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f12706 : AnnotatedLeaf := [⟨⟨44159183616780764,[4, 0, 2, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8707344403403893,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨17048433098737520,[4, 5, 6, 7, 1, 11]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2142632919005757,[4, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t12706 : CornerProof.Search := .done
def c12710 : Cut := ⟨12710,[(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]⟩
def f12710 : AnnotatedLeaf := [⟨⟨12713619594374398,[0, 6, 7, 10, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨13689070234452450,[0, 2, 10, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨31178887585840873,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨14476016623260214,[0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t12710 : CornerProof.Search := .done
def c12713 : Cut := ⟨12713,[(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]⟩
def f12713 : AnnotatedLeaf := [⟨⟨12713619594374398,[0, 6, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨13689070234452450,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31178887585840873,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨14476016623260214,[0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t12713 : CornerProof.Search := .done
def c12715 : Cut := ⟨12715,[(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]⟩
def f12715 : AnnotatedLeaf := [⟨⟨21859504375224804,[0, 6, 2, 7, 10, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11437233322543505,[0, 2, 7, 10, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25595249781466789,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨13165606558692836,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12715 : CornerProof.Search := .done
def c12724 : Cut := ⟨12724,[(64847179393594037,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12801608762166142,-8610882487532389),(4079545190056917,4759469388399736),(-1076360310941549,0)]⟩
def f12724 : AnnotatedLeaf := [⟨⟨22003891054455490,[0, 9, 6, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨25076461091589905,[0, 2, 10, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨17350346275248312,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7626895616634227,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t12724 : CornerProof.Search := .done
def c12731 : Cut := ⟨12731,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f12731 : AnnotatedLeaf := [⟨⟨29210199350152270,[2, 7, 10, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19706847666274962,[2, 7, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4384741783311180,[2, 7, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18755805238189522,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t12731 : CornerProof.Search := .done
def c12740 : Cut := ⟨12740,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f12740 : AnnotatedLeaf := [⟨⟨13030632583831025,[2, 10, 1, 3, 5, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨24329086211411980,[0, 6, 2, 7, 10, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12715726270193690,[2, 7, 10, 1, 3, 4, 5, 0, 6]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨21982148972491238,[2, 7, 10, 1, 3, 5, 0]⟩,(.rotate 5 .terminal)⟩]
def t12740 : CornerProof.Search := .done
def c12777 : Cut := ⟨12777,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4099213850781526,-2152720621883098)]⟩
def f12777 : AnnotatedLeaf := [⟨⟨1164575307233007,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨34058092222296014,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5885849324919443,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨30949077183479471,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t12777 : CornerProof.Search := .done
def c12783 : Cut := ⟨12783,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f12783 : AnnotatedLeaf := [⟨⟨17447073561791585,[9, 6, 2, 1, 11, 5, 4, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨12475982932190959,[4, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.rotate 1 .terminal)⟩,⟨⟨38279063480826619,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨3855474063118771,[9, 6, 2, 7, 10, 1, 8, 5, 4, 0]⟩,(.rotate 1 .terminal)⟩]
def t12783 : CornerProof.Search := .done
def c12784 : Cut := ⟨12784,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f12784 : AnnotatedLeaf := [⟨⟨33468271055309236,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11581900244179676,[4, 0, 9, 6, 2, 1, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨18208642004002205,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨8798780734436817,[4, 0, 6, 2, 7, 10, 1, 11, 3]⟩,(.rotate 2 .terminal)⟩]
def t12784 : CornerProof.Search := .done
def cuts : List Cut := [c12612,c12622,c12640,c12673,c12674,c12678,c12679,c12682,c12706,c12710,c12713,c12715,c12724,c12731,c12740,c12777,c12783,c12784]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12612,t12612,c12612.box),(f12622,t12622,c12622.box),(f12640,t12640,c12640.box),(f12673,t12673,c12673.box),(f12674,t12674,c12674.box),(f12678,t12678,c12678.box),(f12679,t12679,c12679.box),(f12682,t12682,c12682.box),(f12706,t12706,c12706.box),(f12710,t12710,c12710.box),(f12713,t12713,c12713.box),(f12715,t12715,c12715.box),(f12724,t12724,c12724.box),(f12731,t12731,c12731.box),(f12740,t12740,c12740.box),(f12777,t12777,c12777.box),(f12783,t12783,c12783.box),(f12784,t12784,c12784.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12612 : FifthStrict.CornerKernel.rawCheck f12612 t12612 c12612.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12612 : StrictCut c12612 := physical c12612 f12612 t12612 check12612
theorem check12622 : FifthStrict.CornerKernel.rawCheck f12622 t12622 c12622.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12622 : StrictCut c12622 := physical c12622 f12622 t12622 check12622
theorem check12640 : FifthStrict.CornerKernel.rawCheck f12640 t12640 c12640.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12640 : StrictCut c12640 := physical c12640 f12640 t12640 check12640
theorem check12673 : FifthStrict.CornerKernel.rawCheck f12673 t12673 c12673.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12673 : StrictCut c12673 := physical c12673 f12673 t12673 check12673
theorem check12674 : FifthStrict.CornerKernel.rawCheck f12674 t12674 c12674.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12674 : StrictCut c12674 := physical c12674 f12674 t12674 check12674
theorem check12678 : FifthStrict.CornerKernel.rawCheck f12678 t12678 c12678.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12678 : StrictCut c12678 := physical c12678 f12678 t12678 check12678
theorem check12679 : FifthStrict.CornerKernel.rawCheck f12679 t12679 c12679.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12679 : StrictCut c12679 := physical c12679 f12679 t12679 check12679
theorem check12682 : FifthStrict.CornerKernel.rawCheck f12682 t12682 c12682.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12682 : StrictCut c12682 := physical c12682 f12682 t12682 check12682
theorem check12706 : FifthStrict.CornerKernel.rawCheck f12706 t12706 c12706.box = true := check_of_batch batchCheckOK 8 rfl
theorem area12706 : StrictCut c12706 := physical c12706 f12706 t12706 check12706
theorem check12710 : FifthStrict.CornerKernel.rawCheck f12710 t12710 c12710.box = true := check_of_batch batchCheckOK 9 rfl
theorem area12710 : StrictCut c12710 := physical c12710 f12710 t12710 check12710
theorem check12713 : FifthStrict.CornerKernel.rawCheck f12713 t12713 c12713.box = true := check_of_batch batchCheckOK 10 rfl
theorem area12713 : StrictCut c12713 := physical c12713 f12713 t12713 check12713
theorem check12715 : FifthStrict.CornerKernel.rawCheck f12715 t12715 c12715.box = true := check_of_batch batchCheckOK 11 rfl
theorem area12715 : StrictCut c12715 := physical c12715 f12715 t12715 check12715
theorem check12724 : FifthStrict.CornerKernel.rawCheck f12724 t12724 c12724.box = true := check_of_batch batchCheckOK 12 rfl
theorem area12724 : StrictCut c12724 := physical c12724 f12724 t12724 check12724
theorem check12731 : FifthStrict.CornerKernel.rawCheck f12731 t12731 c12731.box = true := check_of_batch batchCheckOK 13 rfl
theorem area12731 : StrictCut c12731 := physical c12731 f12731 t12731 check12731
theorem check12740 : FifthStrict.CornerKernel.rawCheck f12740 t12740 c12740.box = true := check_of_batch batchCheckOK 14 rfl
theorem area12740 : StrictCut c12740 := physical c12740 f12740 t12740 check12740
theorem check12777 : FifthStrict.CornerKernel.rawCheck f12777 t12777 c12777.box = true := check_of_batch batchCheckOK 15 rfl
theorem area12777 : StrictCut c12777 := physical c12777 f12777 t12777 check12777
theorem check12783 : FifthStrict.CornerKernel.rawCheck f12783 t12783 c12783.box = true := check_of_batch batchCheckOK 16 rfl
theorem area12783 : StrictCut c12783 := physical c12783 f12783 t12783 check12783
theorem check12784 : FifthStrict.CornerKernel.rawCheck f12784 t12784 c12784.box = true := check_of_batch batchCheckOK 17 rfl
theorem area12784 : StrictCut c12784 := physical c12784 f12784 t12784 check12784
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12612
  · exact area12622
  · exact area12640
  · exact area12673
  · exact area12674
  · exact area12678
  · exact area12679
  · exact area12682
  · exact area12706
  · exact area12710
  · exact area12713
  · exact area12715
  · exact area12724
  · exact area12731
  · exact area12740
  · exact area12777
  · exact area12783
  · exact area12784
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0475
