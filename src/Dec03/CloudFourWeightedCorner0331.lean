import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0331
def c16798 : Cut := ⟨16798,[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(3537118876014220,14148475504056880),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-6458161865649292,-907563235179881)]⟩
def f16798 : AnnotatedLeaf := [⟨⟨37007446835094669,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6181654821520331,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal)))⟩,⟨⟨19045822388698965,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9822669992613969,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t16798 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done .done) .done)
def c16800 : Cut := ⟨16800,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16800 : AnnotatedLeaf := [⟨⟨17329999444477416,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14219816712349489,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨17442077249783257,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23065700631317772,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t16800 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done .done) .done)
def c16838 : Cut := ⟨16838,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-8072702332061615),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f16838 : AnnotatedLeaf := [⟨⟨3371848211546428,[0, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨12473231857784168,[0, 6, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨27796528765397697,[2, 7, 1, 8, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨28415985203199641,[0, 6, 2, 7, 1, 8, 5]⟩,.terminal⟩]
def t16838 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c16839 : Cut := ⟨16839,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-8072702332061615),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f16839 : AnnotatedLeaf := [⟨⟨3371848211546428,[0, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨12473231857784168,[0, 6, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨27796528765397697,[2, 7, 1, 8, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨28415985203199641,[0, 6, 2, 7, 1, 8, 5]⟩,.terminal⟩]
def t16839 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c16840 : Cut := ⟨16840,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f16840 : AnnotatedLeaf := [⟨⟨3371848211546428,[0, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨12473231857784168,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27796528765397697,[2, 7, 1, 8, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨28415985203199641,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩]
def t16840 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c16841 : Cut := ⟨16841,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16841 : AnnotatedLeaf := [⟨⟨3371848211546428,[0, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨12473231857784168,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27796528765397697,[2, 7, 1, 8, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨28415985203199641,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩]
def t16841 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c16843 : Cut := ⟨16843,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f16843 : AnnotatedLeaf := [⟨⟨3371848211546428,[0, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨12473231857784168,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27796528765397697,[2, 7, 1, 8, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨28415985203199641,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩]
def t16843 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c16844 : Cut := ⟨16844,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f16844 : AnnotatedLeaf := [⟨⟨3371848211546428,[0, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨12473231857784168,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27796528765397697,[2, 7, 1, 8, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨28415985203199641,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩]
def t16844 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def cuts : List Cut := [c16798,c16800,c16838,c16839,c16840,c16841,c16843,c16844]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16798,t16798,c16798.box),(f16800,t16800,c16800.box),(f16838,t16838,c16838.box),(f16839,t16839,c16839.box),(f16840,t16840,c16840.box),(f16841,t16841,c16841.box),(f16843,t16843,c16843.box),(f16844,t16844,c16844.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16798 : FifthStrict.CornerKernel.rawCheck f16798 t16798 c16798.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16798 : StrictCut c16798 := physical c16798 f16798 t16798 check16798
theorem check16800 : FifthStrict.CornerKernel.rawCheck f16800 t16800 c16800.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16800 : StrictCut c16800 := physical c16800 f16800 t16800 check16800
theorem check16838 : FifthStrict.CornerKernel.rawCheck f16838 t16838 c16838.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16838 : StrictCut c16838 := physical c16838 f16838 t16838 check16838
theorem check16839 : FifthStrict.CornerKernel.rawCheck f16839 t16839 c16839.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16839 : StrictCut c16839 := physical c16839 f16839 t16839 check16839
theorem check16840 : FifthStrict.CornerKernel.rawCheck f16840 t16840 c16840.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16840 : StrictCut c16840 := physical c16840 f16840 t16840 check16840
theorem check16841 : FifthStrict.CornerKernel.rawCheck f16841 t16841 c16841.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16841 : StrictCut c16841 := physical c16841 f16841 t16841 check16841
theorem check16843 : FifthStrict.CornerKernel.rawCheck f16843 t16843 c16843.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16843 : StrictCut c16843 := physical c16843 f16843 t16843 check16843
theorem check16844 : FifthStrict.CornerKernel.rawCheck f16844 t16844 c16844.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16844 : StrictCut c16844 := physical c16844 f16844 t16844 check16844
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16798
  · exact area16800
  · exact area16838
  · exact area16839
  · exact area16840
  · exact area16841
  · exact area16843
  · exact area16844
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0331
