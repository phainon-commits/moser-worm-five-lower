import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0224
def c19357 : Cut := ⟨19357,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-6799241983428197),(-3229080932824647,0),(-3399620991714099,-2719696793371279),(0,538180155470774)]⟩
def f19357 : AnnotatedLeaf := [⟨⟨519368943567051,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨241055277900341,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2657207868703627,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9857293450341788,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14244278017495673,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨540443051613498,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨39654695479621085,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨4343251948684870,[2, 10, 1, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t19357 : CornerProof.Search := (.branch (1,0) .done .done)
def c20242 : Cut := ⟨20242,[(16506554754733027,18864634005409174),(120262041784483484,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]⟩
def f20242 : AnnotatedLeaf := [⟨⟨2843210501982118,[0, 9, 8, 10, 1, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5068334596579650,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1990046209819284,[0, 9, 8, 1, 3, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11103331041516802,[2, 1, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨719131114280355,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15703508674142976,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18253268010819102,[0, 2, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16376763888787645,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t20242 : CornerProof.Search := (.branch (1,3) .done .done)
def c21555 : Cut := ⟨21555,[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,0),(0,8610882487532388)]⟩
def f21555 : AnnotatedLeaf := [⟨⟨3661332822179963,[4, 2, 1, 11, 8]⟩,.terminal⟩,⟨⟨15184561179220574,[2, 10, 1, 4, 6]⟩,.terminal⟩,⟨⟨13878531122341186,[4, 9, 7, 1, 11]⟩,.terminal⟩,⟨⟨17570950022934676,[2, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨46206499831257,[2, 7, 1, 4, 12]⟩,.terminal⟩,⟨⟨15594683316755716,[4, 2, 7, 10, 1, 11]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4176148374841534,[2, 1, 8, 5, 6]⟩,.terminal⟩,⟨⟨1945180699823027,[2, 7, 10, 1, 5, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t21555 : CornerProof.Search := (.branch (2,3) .done .done)
def c21556 : Cut := ⟨21556,[(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-10878787173485114),(11289260375618408,16325572428224081),(-10878787173485114,0),(0,7546823128469055)]⟩
def f21556 : AnnotatedLeaf := [⟨⟨4584091135029090,[4, 0, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3495749230377761,[4, 2, 7, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23395085788950609,[4, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2973222289652507,[2, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7829113588800551,[2, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨9187374161731028,[2, 10, 1, 8, 4, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9383423780041859,[4, 9, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11209534063344527,[2, 10, 1, 5, 12]⟩,.terminal⟩]
def t21556 : CornerProof.Search := (.branch (1,3) .done .done)
def c27336 : Cut := ⟨27336,[(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(0,1359848396685639),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-12916323731298583,-8610882487532389),(0,8159090380113834),(-8610882487532389,0)]⟩
def f27336 : AnnotatedLeaf := [⟨⟨51954966401271,[0, 9, 6, 2, 7, 11, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨790857313933315,[0, 6, 2, 7, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1704467621491248,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨386951225151760,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2297702948747902,[0, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨566011031507626,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨954234145250478,[0, 6, 2, 1, 8, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨65305414785444332,[0, 6, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t27336 : CornerProof.Search := (.branch (1,3) .done .done)
def c28623 : Cut := ⟨28623,[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f28623 : AnnotatedLeaf := [⟨⟨9712763950670272,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨3290422340940457,[2, 10, 1, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨349586769306247,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8381180828461570,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1670702012760997,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20397339057430739,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5979155052093648,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨22276444026264002,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t28623 : CornerProof.Search := (.branch (1,3) .done .done)
def c29595 : Cut := ⟨29595,[(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-2719696793371279),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f29595 : AnnotatedLeaf := [⟨⟨554302177445632,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10048171865077732,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16352235971803529,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11773849785193700,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5391875854872591,[2, 7, 10, 1, 8, 4, 12, 0, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨14086205936217294,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6848202416417191,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7002750030900264,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t29595 : CornerProof.Search := (.branch (1,0) .done .done)
def c31754 : Cut := ⟨31754,[(66026219018932111,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f31754 : AnnotatedLeaf := [⟨⟨6562831501769686,[2, 1, 8, 5, 12, 9]⟩,.terminal⟩,⟨⟨1646220587631097,[0, 6, 2, 1, 11, 3, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5725039545226504,[2, 10, 1, 8, 5, 12, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨5664240157623467,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10687595029842022,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨7466065588757363,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20131093144592284,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14174508482485509,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t31754 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c19357,c20242,c21555,c21556,c27336,c28623,c29595,c31754]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19357,t19357,c19357.box),(f20242,t20242,c20242.box),(f21555,t21555,c21555.box),(f21556,t21556,c21556.box),(f27336,t27336,c27336.box),(f28623,t28623,c28623.box),(f29595,t29595,c29595.box),(f31754,t31754,c31754.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19357 : FifthStrict.CornerKernel.rawCheck f19357 t19357 c19357.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19357 : StrictCut c19357 := physical c19357 f19357 t19357 check19357
theorem check20242 : FifthStrict.CornerKernel.rawCheck f20242 t20242 c20242.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20242 : StrictCut c20242 := physical c20242 f20242 t20242 check20242
theorem check21555 : FifthStrict.CornerKernel.rawCheck f21555 t21555 c21555.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21555 : StrictCut c21555 := physical c21555 f21555 t21555 check21555
theorem check21556 : FifthStrict.CornerKernel.rawCheck f21556 t21556 c21556.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21556 : StrictCut c21556 := physical c21556 f21556 t21556 check21556
theorem check27336 : FifthStrict.CornerKernel.rawCheck f27336 t27336 c27336.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27336 : StrictCut c27336 := physical c27336 f27336 t27336 check27336
theorem check28623 : FifthStrict.CornerKernel.rawCheck f28623 t28623 c28623.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28623 : StrictCut c28623 := physical c28623 f28623 t28623 check28623
theorem check29595 : FifthStrict.CornerKernel.rawCheck f29595 t29595 c29595.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29595 : StrictCut c29595 := physical c29595 f29595 t29595 check29595
theorem check31754 : FifthStrict.CornerKernel.rawCheck f31754 t31754 c31754.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31754 : StrictCut c31754 := physical c31754 f31754 t31754 check31754
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19357
  · exact area20242
  · exact area21555
  · exact area21556
  · exact area27336
  · exact area28623
  · exact area29595
  · exact area31754
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0224
