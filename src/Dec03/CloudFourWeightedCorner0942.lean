import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0942
def c26783 : Cut := ⟨26783,[(66026219018932111,70742377520284405),(336026293221350912,337794852659358022),(0,14148475504056880),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-2152720621883098,0)]⟩
def f26783 : AnnotatedLeaf := [⟨⟨37113365698672753,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4832171159313965,[0, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨28038657773747853,[0, 6, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨2073399406193363,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩]
def t26783 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (1,1) (.branch (0,1) .done .done) (.branch (0,0) (.branch (0,1) .done .done) .done))) .done)
def c26871 : Cut := ⟨26871,[(62489100142917890,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-12890752652902344,-10841121227929607),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f26871 : AnnotatedLeaf := [⟨⟨16439984483671170,[0, 9, 6, 7, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨7068651391460213,[0, 2, 10, 3, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25272157724823653,[0, 9, 2, 10, 3, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23276800437972898,[0, 9, 6, 7, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t26871 : CornerProof.Search := (.branch (0,1) .done (.branch (0,0) (.branch (0,3) .done (.branch (1,0) .done (.branch (2,0) .done (.branch (1,3) .done .done)))) .done))
def c27139 : Cut := ⟨27139,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f27139 : AnnotatedLeaf := [⟨⟨5532537039768370,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2154841062857692,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨10978051203994022,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨53392164731307850,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27139 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (2,1) .done .done) .done)) .done) .done))
def c27300 : Cut := ⟨27300,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,4305441243766194)]⟩
def f27300 : AnnotatedLeaf := [⟨⟨5350443885871843,[2, 7, 10, 11, 12, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12758156362878451,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19732576439305126,[2, 7, 10, 11, 8, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨34216417349872514,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t27300 : CornerProof.Search := (.branch (0,0) .done (.branch (2,0) (.branch (0,1) (.branch (0,3) (.branch (1,0) (.branch (2,1) .done .done) .done) .done) .done) .done))
def c27440 : Cut := ⟨27440,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27440 : AnnotatedLeaf := [⟨⟨30369848266643487,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12729948926047303,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18313478885798362,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10644317959438783,[0, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t27440 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (0,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done) (.branch (0,1) .done .done)))
def c27510 : Cut := ⟨27510,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-8610882487532389,0)]⟩
def f27510 : AnnotatedLeaf := [⟨⟨29925048700207968,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6834491657711624,[0, 9, 5, 11, 7]⟩,.terminal⟩,⟨⟨17429102415285599,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨17868951264722742,[5, 10, 1, 7, 0]⟩,.terminal⟩]
def t27510 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done (.branch (2,0) .done .done)) (.branch (1,3) .done (.branch (2,1) (.branch (2,0) .done .done) .done)))
def c27812 : Cut := ⟨27812,[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,14148475504056880),(2719696793371278,4079545190056917),(0,4305441243766194),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f27812 : AnnotatedLeaf := [⟨⟨28135389861674796,[0, 8, 5, 3, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨3180231363624308,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨16044145890260763,[0, 2, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24697826922368066,[0, 2, 5, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t27812 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (0,3) .done (.branch (0,0) (.branch (1,2) (.branch (0,1) .done .done) .done) .done))))
def c27827 : Cut := ⟨27827,[(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-7987868206024822,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f27827 : AnnotatedLeaf := [⟨⟨35665152894274417,[0, 9, 8, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16990299481825917,[0, 9, 2, 10, 1, 5, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨665329599203182,[0, 9, 7, 2, 1, 11, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18736812062624418,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t27827 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (1,0) (.branch (1,1) (.branch (1,3) .done (.branch (2,1) .done .done)) .done) .done)) .done)
def cuts : List Cut := [c26783,c26871,c27139,c27300,c27440,c27510,c27812,c27827]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26783,t26783,c26783.box),(f26871,t26871,c26871.box),(f27139,t27139,c27139.box),(f27300,t27300,c27300.box),(f27440,t27440,c27440.box),(f27510,t27510,c27510.box),(f27812,t27812,c27812.box),(f27827,t27827,c27827.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26783 : FifthStrict.CornerKernel.rawCheck f26783 t26783 c26783.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26783 : StrictCut c26783 := physical c26783 f26783 t26783 check26783
theorem check26871 : FifthStrict.CornerKernel.rawCheck f26871 t26871 c26871.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26871 : StrictCut c26871 := physical c26871 f26871 t26871 check26871
theorem check27139 : FifthStrict.CornerKernel.rawCheck f27139 t27139 c27139.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27139 : StrictCut c27139 := physical c27139 f27139 t27139 check27139
theorem check27300 : FifthStrict.CornerKernel.rawCheck f27300 t27300 c27300.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27300 : StrictCut c27300 := physical c27300 f27300 t27300 check27300
theorem check27440 : FifthStrict.CornerKernel.rawCheck f27440 t27440 c27440.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27440 : StrictCut c27440 := physical c27440 f27440 t27440 check27440
theorem check27510 : FifthStrict.CornerKernel.rawCheck f27510 t27510 c27510.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27510 : StrictCut c27510 := physical c27510 f27510 t27510 check27510
theorem check27812 : FifthStrict.CornerKernel.rawCheck f27812 t27812 c27812.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27812 : StrictCut c27812 := physical c27812 f27812 t27812 check27812
theorem check27827 : FifthStrict.CornerKernel.rawCheck f27827 t27827 c27827.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27827 : StrictCut c27827 := physical c27827 f27827 t27827 check27827
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26783
  · exact area26871
  · exact area27139
  · exact area27300
  · exact area27440
  · exact area27510
  · exact area27812
  · exact area27827
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0942
