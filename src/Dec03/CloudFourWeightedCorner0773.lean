import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0773
def c19441 : Cut := ⟨19441,[(56593902016227524,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,10611356628042660),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-2152720621883098,0)]⟩
def f19441 : AnnotatedLeaf := [⟨⟨3628244119112935,[0, 9, 7, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨17148864955694951,[0, 9, 2, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3750197705912050,[0, 2, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15125206618435592,[7, 10, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4428896078479495,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27976184560292910,[7, 10, 11, 5, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩]
def t19441 : CornerProof.Search := (.branch (0,0) (.branch (2,0) (.branch (0,3) .done .done) (.branch (1,3) .done .done)) .done)
def c19471 : Cut := ⟨19471,[(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f19471 : AnnotatedLeaf := [⟨⟨2864409840440457,[0, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨33059273919930534,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11466760772293997,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2545970182997912,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨16752794752820350,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5368384569444684,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩]
def t19471 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) .done .done))) .done)
def c19732 : Cut := ⟨19732,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-1076360310941549)]⟩
def f19732 : AnnotatedLeaf := [⟨⟨11290768324888839,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨13725431937555869,[0, 9, 6, 2, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1639299383666160,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨70609164340171,[0, 9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24511993317007779,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20819491910469115,[0, 9, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩]
def t19732 : CornerProof.Search := (.branch (0,0) (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done) .done)
def c19902 : Cut := ⟨19902,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f19902 : AnnotatedLeaf := [⟨⟨16514441490578541,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7814470677414925,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9155234006489306,[0, 6, 2, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16463894169275392,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2909918318312760,[0, 6, 2, 10, 11, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19199635375857008,[0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t19902 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (1,0) .done .done))) .done)
def c20332 : Cut := ⟨20332,[(58951981266903670,60131020892241743),(328952055469322472,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-10878787173485114,-6799241983428197),(-3229080932824647,-1076360310941549),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f20332 : AnnotatedLeaf := [⟨⟨5413338292141058,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12096680008410370,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12508906372631060,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5682647713731316,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7485627006724499,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28870394644289630,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t20332 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) .done (.branch (1,3) .done .done))))
def c20442 : Cut := ⟨20442,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f20442 : AnnotatedLeaf := [⟨⟨15652747686319449,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3689474915531476,[0, 9, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16368873926151698,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3001523267025651,[0, 9, 6, 2, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14095240373242582,[0, 9, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19249733869657077,[0, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t20442 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done (.branch (1,3) .done .done)) .done))
def c20586 : Cut := ⟨20586,[(63668139768255964,66026219018932111),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f20586 : AnnotatedLeaf := [⟨⟨2543817536979593,[2, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21054244022629638,[2, 1, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨8095991130281890,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨8710440646162109,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15358829227809571,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16294271474065133,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t20586 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done))
def c20640 : Cut := ⟨20640,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f20640 : AnnotatedLeaf := [⟨⟨3090643522871008,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5551207805369406,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11674026598733108,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26930809807421205,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6782742271574188,[2, 7, 10, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18028164031959019,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t20640 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (2,0) (.branch (2,3) .done .done) .done)))
def cuts : List Cut := [c19441,c19471,c19732,c19902,c20332,c20442,c20586,c20640]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19441,t19441,c19441.box),(f19471,t19471,c19471.box),(f19732,t19732,c19732.box),(f19902,t19902,c19902.box),(f20332,t20332,c20332.box),(f20442,t20442,c20442.box),(f20586,t20586,c20586.box),(f20640,t20640,c20640.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19441 : FifthStrict.CornerKernel.rawCheck f19441 t19441 c19441.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19441 : StrictCut c19441 := physical c19441 f19441 t19441 check19441
theorem check19471 : FifthStrict.CornerKernel.rawCheck f19471 t19471 c19471.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19471 : StrictCut c19471 := physical c19471 f19471 t19471 check19471
theorem check19732 : FifthStrict.CornerKernel.rawCheck f19732 t19732 c19732.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19732 : StrictCut c19732 := physical c19732 f19732 t19732 check19732
theorem check19902 : FifthStrict.CornerKernel.rawCheck f19902 t19902 c19902.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19902 : StrictCut c19902 := physical c19902 f19902 t19902 check19902
theorem check20332 : FifthStrict.CornerKernel.rawCheck f20332 t20332 c20332.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20332 : StrictCut c20332 := physical c20332 f20332 t20332 check20332
theorem check20442 : FifthStrict.CornerKernel.rawCheck f20442 t20442 c20442.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20442 : StrictCut c20442 := physical c20442 f20442 t20442 check20442
theorem check20586 : FifthStrict.CornerKernel.rawCheck f20586 t20586 c20586.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20586 : StrictCut c20586 := physical c20586 f20586 t20586 check20586
theorem check20640 : FifthStrict.CornerKernel.rawCheck f20640 t20640 c20640.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20640 : StrictCut c20640 := physical c20640 f20640 t20640 check20640
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19441
  · exact area19471
  · exact area19732
  · exact area19902
  · exact area20332
  · exact area20442
  · exact area20586
  · exact area20640
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0773
