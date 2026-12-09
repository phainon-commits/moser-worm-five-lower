import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0307
def c4621 : Cut := ⟨4621,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f4621 : AnnotatedLeaf := [⟨⟨4822989071455505,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8916206141052789,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨26877139411007172,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨31441259414412469,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t4621 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c4636 : Cut := ⟨4636,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8254306204011643,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-82095216887411)]⟩
def f4636 : AnnotatedLeaf := [⟨⟨27939082077183699,[2, 7, 1, 12, 4, 0, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨192935576937903,[2, 7, 10, 1, 3, 12, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨28058411542461405,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15867164841344928,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t4636 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done .done))
def c4740 : Cut := ⟨4740,[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]⟩
def f4740 : AnnotatedLeaf := [⟨⟨2889123364274460,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨17303992057349277,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨29153219706398985,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22711258909905211,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩]
def t4740 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done .done) .done)
def c4759 : Cut := ⟨4759,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f4759 : AnnotatedLeaf := [⟨⟨39375700260548752,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1118951320991952,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨6822086438494837,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨24740856017892394,[12, 0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t4759 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done .done) .done)
def c4775 : Cut := ⟨4775,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4775 : AnnotatedLeaf := [⟨⟨6796278225352897,[0, 9, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨17513535053921948,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨9593892194991,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47738186866458098,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4775 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done .done))
def c4874 : Cut := ⟨4874,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8692423581521647),(-2719696793371279,-1359848396685640),(-2152720621883098,-106468698070740)]⟩
def f4874 : AnnotatedLeaf := [⟨⟨4683306083437623,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨10895218333433612,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18329267299442092,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨38149802321614607,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t4874 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c4897 : Cut := ⟨4897,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f4897 : AnnotatedLeaf := [⟨⟨3283251454121756,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨33483899050419370,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10978281561144110,[6, 2, 7, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨24312161972242698,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩]
def t4897 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done .done))
def c4973 : Cut := ⟨4973,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4973 : AnnotatedLeaf := [⟨⟨13065680460822351,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6580662153414372,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6111171043575440,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨46300080380115772,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4973 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done .done))
def cuts : List Cut := [c4621,c4636,c4740,c4759,c4775,c4874,c4897,c4973]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4621,t4621,c4621.box),(f4636,t4636,c4636.box),(f4740,t4740,c4740.box),(f4759,t4759,c4759.box),(f4775,t4775,c4775.box),(f4874,t4874,c4874.box),(f4897,t4897,c4897.box),(f4973,t4973,c4973.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4621 : FifthStrict.CornerKernel.rawCheck f4621 t4621 c4621.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4621 : StrictCut c4621 := physical c4621 f4621 t4621 check4621
theorem check4636 : FifthStrict.CornerKernel.rawCheck f4636 t4636 c4636.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4636 : StrictCut c4636 := physical c4636 f4636 t4636 check4636
theorem check4740 : FifthStrict.CornerKernel.rawCheck f4740 t4740 c4740.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4740 : StrictCut c4740 := physical c4740 f4740 t4740 check4740
theorem check4759 : FifthStrict.CornerKernel.rawCheck f4759 t4759 c4759.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4759 : StrictCut c4759 := physical c4759 f4759 t4759 check4759
theorem check4775 : FifthStrict.CornerKernel.rawCheck f4775 t4775 c4775.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4775 : StrictCut c4775 := physical c4775 f4775 t4775 check4775
theorem check4874 : FifthStrict.CornerKernel.rawCheck f4874 t4874 c4874.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4874 : StrictCut c4874 := physical c4874 f4874 t4874 check4874
theorem check4897 : FifthStrict.CornerKernel.rawCheck f4897 t4897 c4897.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4897 : StrictCut c4897 := physical c4897 f4897 t4897 check4897
theorem check4973 : FifthStrict.CornerKernel.rawCheck f4973 t4973 c4973.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4973 : StrictCut c4973 := physical c4973 f4973 t4973 check4973
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4621
  · exact area4636
  · exact area4740
  · exact area4759
  · exact area4775
  · exact area4874
  · exact area4897
  · exact area4973
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0307
