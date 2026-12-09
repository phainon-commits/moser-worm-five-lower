import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0714
def c26685 : Cut := ⟨26685,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-8159090380113836,-4079545190056918),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f26685 : AnnotatedLeaf := [⟨⟨8731475419514760,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨3407968813348165,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27313886091096819,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨32604263713968190,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26685 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,3) (.branch (1,0) .done .done) .done)) .done)
def c27016 : Cut := ⟨27016,[(61310060517579817,66026219018932111),(346637649849393573,367860363105478894),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-5439393586742557),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f27016 : AnnotatedLeaf := [⟨⟨9995951006102505,[2, 10, 1, 12, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨535015602113410,[0, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨50135940730280863,[2, 10, 1, 11, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11390686699431156,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t27016 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (2,1) (.branch (0,0) .done .done) .done) .done))
def c27069 : Cut := ⟨27069,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f27069 : AnnotatedLeaf := [⟨⟨30773459753611060,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨28536239138991945,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1209387419352648,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨11538507725972281,[0, 9, 6, 2, 10, 1, 11, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t27069 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) .done (.branch (0,3) (.branch (1,0) .done .done) .done)))
def c27098 : Cut := ⟨27098,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f27098 : AnnotatedLeaf := [⟨⟨7695541067421677,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9941976625576365,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32428306170425116,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨21991770174504776,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27098 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (0,1) (.branch (1,3) .done .done) .done)) .done)
def c27099 : Cut := ⟨27099,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f27099 : AnnotatedLeaf := [⟨⟨23774468589594119,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5925859670222832,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨17221191125607049,[6, 2, 7, 10, 1, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25136074652503934,[4, 0, 9, 6, 2, 7, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t27099 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done))
def c27115 : Cut := ⟨27115,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f27115 : AnnotatedLeaf := [⟨⟨5883752160702563,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨37207427448144449,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3096120980881801,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25870293448199122,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27115 : CornerProof.Search := (.branch (0,3) (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done)) .done)
def c27138 : Cut := ⟨27138,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f27138 : AnnotatedLeaf := [⟨⟨5532537039768370,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2154841062857692,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10978051203994022,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨53392164731307850,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27138 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (0,1) (.branch (2,3) .done .done) .done) .done))
def c27195 : Cut := ⟨27195,[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f27195 : AnnotatedLeaf := [⟨⟨19250726914611241,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4463738811964333,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24223236728470045,[2, 7, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24119891582882315,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t27195 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (0,3) .done (.branch (0,0) .done .done)) .done))
def cuts : List Cut := [c26685,c27016,c27069,c27098,c27099,c27115,c27138,c27195]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26685,t26685,c26685.box),(f27016,t27016,c27016.box),(f27069,t27069,c27069.box),(f27098,t27098,c27098.box),(f27099,t27099,c27099.box),(f27115,t27115,c27115.box),(f27138,t27138,c27138.box),(f27195,t27195,c27195.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26685 : FifthStrict.CornerKernel.rawCheck f26685 t26685 c26685.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26685 : StrictCut c26685 := physical c26685 f26685 t26685 check26685
theorem check27016 : FifthStrict.CornerKernel.rawCheck f27016 t27016 c27016.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27016 : StrictCut c27016 := physical c27016 f27016 t27016 check27016
theorem check27069 : FifthStrict.CornerKernel.rawCheck f27069 t27069 c27069.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27069 : StrictCut c27069 := physical c27069 f27069 t27069 check27069
theorem check27098 : FifthStrict.CornerKernel.rawCheck f27098 t27098 c27098.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27098 : StrictCut c27098 := physical c27098 f27098 t27098 check27098
theorem check27099 : FifthStrict.CornerKernel.rawCheck f27099 t27099 c27099.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27099 : StrictCut c27099 := physical c27099 f27099 t27099 check27099
theorem check27115 : FifthStrict.CornerKernel.rawCheck f27115 t27115 c27115.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27115 : StrictCut c27115 := physical c27115 f27115 t27115 check27115
theorem check27138 : FifthStrict.CornerKernel.rawCheck f27138 t27138 c27138.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27138 : StrictCut c27138 := physical c27138 f27138 t27138 check27138
theorem check27195 : FifthStrict.CornerKernel.rawCheck f27195 t27195 c27195.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27195 : StrictCut c27195 := physical c27195 f27195 t27195 check27195
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26685
  · exact area27016
  · exact area27069
  · exact area27098
  · exact area27099
  · exact area27115
  · exact area27138
  · exact area27195
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0714
