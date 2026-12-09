import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0448
def c8253 : Cut := ⟨8253,[(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f8253 : AnnotatedLeaf := [⟨⟨34587293966962368,[0, 2, 3, 6, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21889429850279821,[0, 9, 8, 10, 3, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11881018510909501,[0, 2, 10, 11, 6, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨3699851709776244,[0, 9, 8, 10, 11, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t8253 : CornerProof.Search := .done
def c8264 : Cut := ⟨8264,[(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f8264 : AnnotatedLeaf := [⟨⟨43853142044534757,[0, 9, 2, 3, 6, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15811683536221838,[4, 0, 9, 8, 3, 6]⟩,.terminal⟩,⟨⟨3237860213909444,[0, 8, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9154908243261895,[0, 9, 2, 8, 1, 6, 4]⟩,(.rotate 6 .terminal)⟩]
def t8264 : CornerProof.Search := .done
def c8277 : Cut := ⟨8277,[(58951981266903670,61310060517579817),(208247873825337209,208468943755088098),(3537118876014220,5305678314021330),(13598483966856391,14278408165199210),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-8610882487532389,-7534522176590841),(2039772595028458,2379734694199868),(-1883630544147711,-1614540466412324)]⟩
def f8277 : AnnotatedLeaf := [⟨⟨14091048292685285,[0, 9, 2, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20528427097326754,[0, 2, 8, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7832585179569582,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29605533468346313,[0, 9, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8277 : CornerProof.Search := .done
def c8278 : Cut := ⟨8278,[(58951981266903670,61310060517579817),(208468943755088098,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14278408165199210),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-8610882487532389,-7534522176590841),(2039772595028458,2379734694199868),(-1883630544147711,-1614540466412324)]⟩
def f8278 : AnnotatedLeaf := [⟨⟨14091048292685285,[0, 9, 2, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20528427097326754,[0, 2, 8, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7832585179569582,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29605533468346313,[0, 9, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8278 : CornerProof.Search := .done
def c8286 : Cut := ⟨8286,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8286 : AnnotatedLeaf := [⟨⟨11055518582983890,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23317303267728876,[2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15040101627902811,[2, 7, 10, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22644670559312356,[2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t8286 : CornerProof.Search := .done
def c8287 : Cut := ⟨8287,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8287 : AnnotatedLeaf := [⟨⟨11055518582983890,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23317303267728876,[2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15040101627902811,[2, 7, 10, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22644670559312356,[2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t8287 : CornerProof.Search := .done
def c8294 : Cut := ⟨8294,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(0,1359848396685639),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8294 : AnnotatedLeaf := [⟨⟨12657838789365482,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6057519691185853,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14431052021631148,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38911183535745451,[2, 7, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t8294 : CornerProof.Search := .done
def c8295 : Cut := ⟨8295,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(0,1359848396685639),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8295 : AnnotatedLeaf := [⟨⟨4096329605561298,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨5633614172581487,[0, 2, 7, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨20665005493548385,[0, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨41662644766236763,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8295 : CornerProof.Search := .done
def c8296 : Cut := ⟨8296,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8296 : AnnotatedLeaf := [⟨⟨12657838789365482,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6057519691185853,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14431052021631148,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38911183535745451,[2, 7, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t8296 : CornerProof.Search := .done
def c8297 : Cut := ⟨8297,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8297 : AnnotatedLeaf := [⟨⟨4096329605561298,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨5633614172581487,[0, 2, 7, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨20665005493548385,[0, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨41662644766236763,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8297 : CornerProof.Search := .done
def c8311 : Cut := ⟨8311,[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]⟩
def f8311 : AnnotatedLeaf := [⟨⟨12142021780777790,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4865697102995919,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12419498929836150,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨42630376224318075,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t8311 : CornerProof.Search := .done
def c8315 : Cut := ⟨8315,[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]⟩
def f8315 : AnnotatedLeaf := [⟨⟨4854178052936307,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18540645855322483,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨35894516467495190,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12768253662173954,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t8315 : CornerProof.Search := .done
def c8343 : Cut := ⟨8343,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-5476500365368327),(0,2719696793371278),(-12916323731298583,-12378143575827809),(0,5439393586742556),(-4305441243766195,0)]⟩
def f8343 : AnnotatedLeaf := [⟨⟨3637547835367142,[0, 9, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨17327559214055322,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1500818667098506,[0, 2, 7, 1, 3, 5]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨49591668321406964,[0, 6, 2, 7, 1, 5]⟩,(.rotate 4 .terminal)⟩]
def t8343 : CornerProof.Search := .done
def c8344 : Cut := ⟨8344,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4675384931556916),(0,2719696793371278),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]⟩
def f8344 : AnnotatedLeaf := [⟨⟨3637547835367142,[0, 9, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨17327559214055322,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1500818667098506,[0, 2, 7, 1, 3, 5]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨49591668321406964,[0, 6, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def t8344 : CornerProof.Search := .done
def c8345 : Cut := ⟨8345,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8330519359497738,-4305441243766195),(0,2719696793371278),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]⟩
def f8345 : AnnotatedLeaf := [⟨⟨3637547835367142,[0, 9, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨17327559214055322,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1500818667098506,[0, 2, 7, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨49591668321406964,[0, 6, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def t8345 : CornerProof.Search := .done
def c8346 : Cut := ⟨8346,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-7844102497280050,-4305441243766195),(0,2719696793371278),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f8346 : AnnotatedLeaf := [⟨⟨3637547835367142,[0, 9, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨17327559214055322,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1500818667098506,[0, 2, 7, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨49591668321406964,[0, 6, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def t8346 : CornerProof.Search := .done
def c8353 : Cut := ⟨8353,[(61310060517579817,62489100142917890),(314803579965265592,316572139403272702),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8353 : AnnotatedLeaf := [⟨⟨10921747550762555,[2, 7, 1, 11, 5, 12, 0, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨676358518373845,[2, 7, 10, 3, 4, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨16006718871642942,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨44452769097148592,[2, 7, 10, 3, 5, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t8353 : CornerProof.Search := .done
def c8358 : Cut := ⟨8358,[(61310060517579817,62489100142917890),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8358 : AnnotatedLeaf := [⟨⟨10921747550762555,[2, 7, 1, 11, 5, 12, 0, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨676358518373845,[2, 7, 10, 3, 4, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨16006718871642942,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨44452769097148592,[2, 7, 10, 3, 5, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t8358 : CornerProof.Search := .done
def cuts : List Cut := [c8253,c8264,c8277,c8278,c8286,c8287,c8294,c8295,c8296,c8297,c8311,c8315,c8343,c8344,c8345,c8346,c8353,c8358]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8253,t8253,c8253.box),(f8264,t8264,c8264.box),(f8277,t8277,c8277.box),(f8278,t8278,c8278.box),(f8286,t8286,c8286.box),(f8287,t8287,c8287.box),(f8294,t8294,c8294.box),(f8295,t8295,c8295.box),(f8296,t8296,c8296.box),(f8297,t8297,c8297.box),(f8311,t8311,c8311.box),(f8315,t8315,c8315.box),(f8343,t8343,c8343.box),(f8344,t8344,c8344.box),(f8345,t8345,c8345.box),(f8346,t8346,c8346.box),(f8353,t8353,c8353.box),(f8358,t8358,c8358.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8253 : FifthStrict.CornerKernel.rawCheck f8253 t8253 c8253.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8253 : StrictCut c8253 := physical c8253 f8253 t8253 check8253
theorem check8264 : FifthStrict.CornerKernel.rawCheck f8264 t8264 c8264.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8264 : StrictCut c8264 := physical c8264 f8264 t8264 check8264
theorem check8277 : FifthStrict.CornerKernel.rawCheck f8277 t8277 c8277.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8277 : StrictCut c8277 := physical c8277 f8277 t8277 check8277
theorem check8278 : FifthStrict.CornerKernel.rawCheck f8278 t8278 c8278.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8278 : StrictCut c8278 := physical c8278 f8278 t8278 check8278
theorem check8286 : FifthStrict.CornerKernel.rawCheck f8286 t8286 c8286.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8286 : StrictCut c8286 := physical c8286 f8286 t8286 check8286
theorem check8287 : FifthStrict.CornerKernel.rawCheck f8287 t8287 c8287.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8287 : StrictCut c8287 := physical c8287 f8287 t8287 check8287
theorem check8294 : FifthStrict.CornerKernel.rawCheck f8294 t8294 c8294.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8294 : StrictCut c8294 := physical c8294 f8294 t8294 check8294
theorem check8295 : FifthStrict.CornerKernel.rawCheck f8295 t8295 c8295.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8295 : StrictCut c8295 := physical c8295 f8295 t8295 check8295
theorem check8296 : FifthStrict.CornerKernel.rawCheck f8296 t8296 c8296.box = true := check_of_batch batchCheckOK 8 rfl
theorem area8296 : StrictCut c8296 := physical c8296 f8296 t8296 check8296
theorem check8297 : FifthStrict.CornerKernel.rawCheck f8297 t8297 c8297.box = true := check_of_batch batchCheckOK 9 rfl
theorem area8297 : StrictCut c8297 := physical c8297 f8297 t8297 check8297
theorem check8311 : FifthStrict.CornerKernel.rawCheck f8311 t8311 c8311.box = true := check_of_batch batchCheckOK 10 rfl
theorem area8311 : StrictCut c8311 := physical c8311 f8311 t8311 check8311
theorem check8315 : FifthStrict.CornerKernel.rawCheck f8315 t8315 c8315.box = true := check_of_batch batchCheckOK 11 rfl
theorem area8315 : StrictCut c8315 := physical c8315 f8315 t8315 check8315
theorem check8343 : FifthStrict.CornerKernel.rawCheck f8343 t8343 c8343.box = true := check_of_batch batchCheckOK 12 rfl
theorem area8343 : StrictCut c8343 := physical c8343 f8343 t8343 check8343
theorem check8344 : FifthStrict.CornerKernel.rawCheck f8344 t8344 c8344.box = true := check_of_batch batchCheckOK 13 rfl
theorem area8344 : StrictCut c8344 := physical c8344 f8344 t8344 check8344
theorem check8345 : FifthStrict.CornerKernel.rawCheck f8345 t8345 c8345.box = true := check_of_batch batchCheckOK 14 rfl
theorem area8345 : StrictCut c8345 := physical c8345 f8345 t8345 check8345
theorem check8346 : FifthStrict.CornerKernel.rawCheck f8346 t8346 c8346.box = true := check_of_batch batchCheckOK 15 rfl
theorem area8346 : StrictCut c8346 := physical c8346 f8346 t8346 check8346
theorem check8353 : FifthStrict.CornerKernel.rawCheck f8353 t8353 c8353.box = true := check_of_batch batchCheckOK 16 rfl
theorem area8353 : StrictCut c8353 := physical c8353 f8353 t8353 check8353
theorem check8358 : FifthStrict.CornerKernel.rawCheck f8358 t8358 c8358.box = true := check_of_batch batchCheckOK 17 rfl
theorem area8358 : StrictCut c8358 := physical c8358 f8358 t8358 check8358
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8253
  · exact area8264
  · exact area8277
  · exact area8278
  · exact area8286
  · exact area8287
  · exact area8294
  · exact area8295
  · exact area8296
  · exact area8297
  · exact area8311
  · exact area8315
  · exact area8343
  · exact area8344
  · exact area8345
  · exact area8346
  · exact area8353
  · exact area8358
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0448
