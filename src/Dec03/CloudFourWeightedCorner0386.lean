import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0386
def c19591 : Cut := ⟨19591,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f19591 : AnnotatedLeaf := [⟨⟨12915720681294079,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨43900272178606392,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨8565104514212874,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4754895946949345,[6, 2, 7, 10, 1, 11, 3, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1921600716865243,[0, 9, 6, 2, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t19591 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) .done .done))
def c19666 : Cut := ⟨19666,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,14148475504056880),(-9518938776799475,-8159090380113836),(-10225422953944712,-9687242798473938),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f19666 : AnnotatedLeaf := [⟨⟨2379158947395465,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨4960323793830893,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35415392733900661,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7760351764929968,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21542366797870947,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 2 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t19666 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c19679 : Cut := ⟨19679,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,14148475504056880),(-17678029156913310,-16318180760227671),(-8072702332061615,-7534522176590841),(-16318180760227671,-14958332363542032),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f19679 : AnnotatedLeaf := [⟨⟨1819597862062195,[6, 2, 7, 10, 1, 11, 3, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10000743062279552,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2382245822669542,[4, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨22933083984686008,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨34921923306230635,[4, 0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19679 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c19920 : Cut := ⟨19920,[(70742377520284405,75458536021636699),(351943328163414903,353711887601422013),(3537118876014220,14148475504056880),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f19920 : AnnotatedLeaf := [⟨⟨8189105170087694,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8913083309045496,[0, 6, 2, 7, 10, 1, 3, 8, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨28375125492586061,[0, 9, 6, 2, 7, 11, 8, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16708227635355617,[0, 9, 6, 2, 7, 1, 3, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9872052430853066,[0, 6, 2, 7, 11, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t19920 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
def c20010 : Cut := ⟨20010,[(61310060517579817,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f20010 : AnnotatedLeaf := [⟨⟨14320641557104161,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32692649637633387,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨9061057685537267,[0, 2, 10, 1, 3, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10953107797368288,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5030137360284830,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t20010 : CornerProof.Search := (.branch (0,3) (.branch (1,1) .done .done) .done)
def c20047 : Cut := ⟨20047,[(63668139768255964,66026219018932111),(88427971900355503,90196531338362613),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f20047 : AnnotatedLeaf := [⟨⟨8548953957430777,[0, 8, 5, 3, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨26289527700845924,[0, 9, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20148596582702443,[0, 9, 8, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8791824726653960,[0, 9, 8, 5, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8278691070294829,[0, 9, 2, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t20047 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done .done) .done)
def c20051 : Cut := ⟨20051,[(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(3537118876014220,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,6799241983428195),(-4305441243766195,0)]⟩
def f20051 : AnnotatedLeaf := [⟨⟨1552405779534169,[0, 2, 5, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3098679169585335,[0, 9, 2, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19551711537714533,[0, 9, 8, 2, 5, 11, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨23229844083541282,[0, 9, 8, 2, 5, 10, 3, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24624953467552614,[0, 9, 8, 5, 3, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t20051 : CornerProof.Search := (.branch (1,3) (.branch (0,0) .done .done) .done)
def c20154 : Cut := ⟨20154,[(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-10878787173485114,0),(-15069044353181680,-12916323731298583),(-10878787173485114,0),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,0)]⟩
def f20154 : AnnotatedLeaf := [⟨⟨2431406035387168,[0, 2, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20502693384915037,[0, 2, 1, 11, 6]⟩,.terminal⟩,⟨⟨24484206780309456,[0, 8, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16281807904478982,[0, 8, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8357479932837290,[0, 8, 1, 11, 4]⟩,.terminal⟩]
def t20154 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done .done))
def cuts : List Cut := [c19591,c19666,c19679,c19920,c20010,c20047,c20051,c20154]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19591,t19591,c19591.box),(f19666,t19666,c19666.box),(f19679,t19679,c19679.box),(f19920,t19920,c19920.box),(f20010,t20010,c20010.box),(f20047,t20047,c20047.box),(f20051,t20051,c20051.box),(f20154,t20154,c20154.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19591 : FifthStrict.CornerKernel.rawCheck f19591 t19591 c19591.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19591 : StrictCut c19591 := physical c19591 f19591 t19591 check19591
theorem check19666 : FifthStrict.CornerKernel.rawCheck f19666 t19666 c19666.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19666 : StrictCut c19666 := physical c19666 f19666 t19666 check19666
theorem check19679 : FifthStrict.CornerKernel.rawCheck f19679 t19679 c19679.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19679 : StrictCut c19679 := physical c19679 f19679 t19679 check19679
theorem check19920 : FifthStrict.CornerKernel.rawCheck f19920 t19920 c19920.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19920 : StrictCut c19920 := physical c19920 f19920 t19920 check19920
theorem check20010 : FifthStrict.CornerKernel.rawCheck f20010 t20010 c20010.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20010 : StrictCut c20010 := physical c20010 f20010 t20010 check20010
theorem check20047 : FifthStrict.CornerKernel.rawCheck f20047 t20047 c20047.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20047 : StrictCut c20047 := physical c20047 f20047 t20047 check20047
theorem check20051 : FifthStrict.CornerKernel.rawCheck f20051 t20051 c20051.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20051 : StrictCut c20051 := physical c20051 f20051 t20051 check20051
theorem check20154 : FifthStrict.CornerKernel.rawCheck f20154 t20154 c20154.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20154 : StrictCut c20154 := physical c20154 f20154 t20154 check20154
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19591
  · exact area19666
  · exact area19679
  · exact area19920
  · exact area20010
  · exact area20047
  · exact area20051
  · exact area20154
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0386
