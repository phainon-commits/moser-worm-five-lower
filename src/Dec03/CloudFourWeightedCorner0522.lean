import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0522
def c11196 : Cut := ⟨11196,[(56593902016227524,58951981266903670),(318340698841279812,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-640715950058924),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f11196 : AnnotatedLeaf := [⟨⟨23689985336575836,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨38274526158249776,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8260081539856106,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1833001003246215,[0, 9, 2, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t11196 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done .done) .done))
def c11234 : Cut := ⟨11234,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f11234 : AnnotatedLeaf := [⟨⟨15844799981462571,[0, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27113944110611005,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25156452442904191,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨3942397502950167,[0, 9, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩]
def t11234 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (2,3) .done .done) .done) .done)
def c11442 : Cut := ⟨11442,[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-15069044353181680,-12916323731298583),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11442 : AnnotatedLeaf := [⟨⟨18973761787287910,[2, 7, 10, 1, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23930831166981350,[0, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18277048583865419,[0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10875952499793255,[0, 2, 7, 1, 11]⟩,.terminal⟩]
def t11442 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) (.branch (1,3) .done .done) .done))
def c11459 : Cut := ⟨11459,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9298430109108443),(-2719696793371279,-1359848396685640),(-2152720621883098,-684699905459675)]⟩
def f11459 : AnnotatedLeaf := [⟨⟨7681400341052485,[0, 6, 2, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9242658540129403,[0, 9, 6, 2, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10858517876685402,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨44275017280060644,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t11459 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def c11730 : Cut := ⟨11730,[(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-6119317785085377),(1076360310941548,2152720621883097)]⟩
def f11730 : AnnotatedLeaf := [⟨⟨14122860179029647,[9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2009090523521214,[2, 1, 6, 4, 12, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36054708965782891,[9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19870934369594182,[4, 7, 9, 10, 1, 11, 6]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩]
def t11730 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (1,3) .done .done)) .done)
def c11763 : Cut := ⟨11763,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]⟩
def f11763 : AnnotatedLeaf := [⟨⟨19213862446423492,[0, 9, 5, 11, 4]⟩,.terminal⟩,⟨⟨24719872630335767,[5, 1, 11, 0, 9]⟩,.terminal⟩,⟨⟨23298301464008293,[0, 2, 11, 7]⟩,.terminal⟩,⟨⟨4825557497160382,[0, 9, 5, 3, 7]⟩,.terminal⟩]
def t11763 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (1,0) .done .done)) .done)
def c11777 : Cut := ⟨11777,[(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f11777 : AnnotatedLeaf := [⟨⟨3614724669704814,[4, 7, 12, 9, 8, 5, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨23346466177668658,[4, 7, 12, 9, 2, 8, 3, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨9382499118229242,[4, 7, 12, 9, 2, 8, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨35713904072325220,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩]
def t11777 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,3) .done .done) .done) .done)
def c11801 : Cut := ⟨11801,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f11801 : AnnotatedLeaf := [⟨⟨4413558619588522,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨39974886464802263,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15643662736920741,[7, 0, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨12025486216616408,[7, 0, 2, 5, 10, 1, 6, 4]⟩,.terminal⟩]
def t11801 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)
def cuts : List Cut := [c11196,c11234,c11442,c11459,c11730,c11763,c11777,c11801]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11196,t11196,c11196.box),(f11234,t11234,c11234.box),(f11442,t11442,c11442.box),(f11459,t11459,c11459.box),(f11730,t11730,c11730.box),(f11763,t11763,c11763.box),(f11777,t11777,c11777.box),(f11801,t11801,c11801.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11196 : FifthStrict.CornerKernel.rawCheck f11196 t11196 c11196.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11196 : StrictCut c11196 := physical c11196 f11196 t11196 check11196
theorem check11234 : FifthStrict.CornerKernel.rawCheck f11234 t11234 c11234.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11234 : StrictCut c11234 := physical c11234 f11234 t11234 check11234
theorem check11442 : FifthStrict.CornerKernel.rawCheck f11442 t11442 c11442.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11442 : StrictCut c11442 := physical c11442 f11442 t11442 check11442
theorem check11459 : FifthStrict.CornerKernel.rawCheck f11459 t11459 c11459.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11459 : StrictCut c11459 := physical c11459 f11459 t11459 check11459
theorem check11730 : FifthStrict.CornerKernel.rawCheck f11730 t11730 c11730.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11730 : StrictCut c11730 := physical c11730 f11730 t11730 check11730
theorem check11763 : FifthStrict.CornerKernel.rawCheck f11763 t11763 c11763.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11763 : StrictCut c11763 := physical c11763 f11763 t11763 check11763
theorem check11777 : FifthStrict.CornerKernel.rawCheck f11777 t11777 c11777.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11777 : StrictCut c11777 := physical c11777 f11777 t11777 check11777
theorem check11801 : FifthStrict.CornerKernel.rawCheck f11801 t11801 c11801.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11801 : StrictCut c11801 := physical c11801 f11801 t11801 check11801
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11196
  · exact area11234
  · exact area11442
  · exact area11459
  · exact area11730
  · exact area11763
  · exact area11777
  · exact area11801
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0522
