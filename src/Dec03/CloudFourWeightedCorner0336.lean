import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0336
def c19252 : Cut := ⟨19252,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19252 : AnnotatedLeaf := [⟨⟨10170213660542163,[8, 1, 11, 4, 0, 9, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21484103333116624,[0, 9, 2, 10, 1, 3, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28670260196213497,[0, 7, 8, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11733016848055650,[0, 9, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t19252 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done .done) .done)
def c19413 : Cut := ⟨19413,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,10611356628042660),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,4079545190056917),(-4305441243766195,0)]⟩
def f19413 : AnnotatedLeaf := [⟨⟨7811250719582217,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20132013752413713,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14846013849843306,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨29268315716088699,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t19413 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done .done) .done)
def c19549 : Cut := ⟨19549,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13992684042240132,-12916323731298583),(-17678029156913310,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f19549 : AnnotatedLeaf := [⟨⟨17455703701103799,[4, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17390761362131552,[2, 7, 10, 1, 0, 4, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17698856431692452,[0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19512272543000130,[0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t19549 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) .done .done))
def c19633 : Cut := ⟨19633,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f19633 : AnnotatedLeaf := [⟨⟨11872111111431410,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2891966321697667,[6, 2, 7, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨50946976426231688,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6346540178567170,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t19633 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done .done) .done)
def c19736 : Cut := ⟨19736,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f19736 : AnnotatedLeaf := [⟨⟨8262825357181964,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6665213741624942,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨34737211987673392,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22392342951447636,[0, 9, 6, 2, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t19736 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done .done) .done)
def c19758 : Cut := ⟨19758,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,0),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f19758 : AnnotatedLeaf := [⟨⟨23654433416749767,[2, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨4600017223221650,[0, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9094993497645869,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34708149900310647,[2, 7, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t19758 : CornerProof.Search := (.branch (1,3) (.branch (1,1) .done .done) .done)
def c19763 : Cut := ⟨19763,[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f19763 : AnnotatedLeaf := [⟨⟨20206187225436783,[0, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6153850822427848,[0, 6, 2, 7, 11, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18292500668096006,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27405055321967297,[0, 6, 2, 1, 8, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t19763 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
def c19889 : Cut := ⟨19889,[(9432317002704587,14148475504056880),(367860363105478894,389083076361564214),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(3229080932824645,4305441243766194)]⟩
def f19889 : AnnotatedLeaf := [⟨⟨29069109283848224,[0, 2, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨704476689308614,[0, 2, 1, 3, 8, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨41754715276246885,[0, 9, 6, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨529292788524211,[0, 9, 2, 3, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩]
def t19889 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done .done) .done)
def cuts : List Cut := [c19252,c19413,c19549,c19633,c19736,c19758,c19763,c19889]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19252,t19252,c19252.box),(f19413,t19413,c19413.box),(f19549,t19549,c19549.box),(f19633,t19633,c19633.box),(f19736,t19736,c19736.box),(f19758,t19758,c19758.box),(f19763,t19763,c19763.box),(f19889,t19889,c19889.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19252 : FifthStrict.CornerKernel.rawCheck f19252 t19252 c19252.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19252 : StrictCut c19252 := physical c19252 f19252 t19252 check19252
theorem check19413 : FifthStrict.CornerKernel.rawCheck f19413 t19413 c19413.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19413 : StrictCut c19413 := physical c19413 f19413 t19413 check19413
theorem check19549 : FifthStrict.CornerKernel.rawCheck f19549 t19549 c19549.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19549 : StrictCut c19549 := physical c19549 f19549 t19549 check19549
theorem check19633 : FifthStrict.CornerKernel.rawCheck f19633 t19633 c19633.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19633 : StrictCut c19633 := physical c19633 f19633 t19633 check19633
theorem check19736 : FifthStrict.CornerKernel.rawCheck f19736 t19736 c19736.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19736 : StrictCut c19736 := physical c19736 f19736 t19736 check19736
theorem check19758 : FifthStrict.CornerKernel.rawCheck f19758 t19758 c19758.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19758 : StrictCut c19758 := physical c19758 f19758 t19758 check19758
theorem check19763 : FifthStrict.CornerKernel.rawCheck f19763 t19763 c19763.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19763 : StrictCut c19763 := physical c19763 f19763 t19763 check19763
theorem check19889 : FifthStrict.CornerKernel.rawCheck f19889 t19889 c19889.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19889 : StrictCut c19889 := physical c19889 f19889 t19889 check19889
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19252
  · exact area19413
  · exact area19549
  · exact area19633
  · exact area19736
  · exact area19758
  · exact area19763
  · exact area19889
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0336
