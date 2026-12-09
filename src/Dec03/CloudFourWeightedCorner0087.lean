import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0087
def c3698 : Cut := ⟨3698,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f3698 : AnnotatedLeaf := [⟨⟨11320141222683973,[12, 0, 6, 2, 1, 11, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨22126705995607029,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨23972977917991533,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14637768901645400,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t3698 : CornerProof.Search := (.branch (2,3) .done .done)
def c3789 : Cut := ⟨3789,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f3789 : AnnotatedLeaf := [⟨⟨18643207374471705,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13387072750556634,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20739296203818137,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19288017709081458,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t3789 : CornerProof.Search := (.branch (2,0) .done .done)
def c3952 : Cut := ⟨3952,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3952 : AnnotatedLeaf := [⟨⟨24381504075849307,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨511034762759994,[0, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19851988142149536,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27313067057169098,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t3952 : CornerProof.Search := (.branch (1,3) .done .done)
def c3954 : Cut := ⟨3954,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3954 : AnnotatedLeaf := [⟨⟨24381504075849307,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨511034762759994,[0, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19851988142149536,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27313067057169098,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t3954 : CornerProof.Search := (.branch (1,3) .done .done)
def c3987 : Cut := ⟨3987,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f3987 : AnnotatedLeaf := [⟨⟨14328591901947790,[0, 9, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨29668845546705512,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8678153583828752,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19382003005445880,[0, 8, 5, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t3987 : CornerProof.Search := (.branch (2,0) .done .done)
def c3989 : Cut := ⟨3989,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f3989 : AnnotatedLeaf := [⟨⟨20267833526148734,[0, 9, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨22105969931839846,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20745282100212462,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨8938508479726892,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t3989 : CornerProof.Search := (.branch (1,3) .done .done)
def c3990 : Cut := ⟨3990,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f3990 : AnnotatedLeaf := [⟨⟨1758412892453864,[0, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3131117985211736,[0, 9, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨34183734509391524,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨32984328650870810,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t3990 : CornerProof.Search := (.branch (1,3) .done .done)
def c4046 : Cut := ⟨4046,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8072702332061615,-7534522176590841),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f4046 : AnnotatedLeaf := [⟨⟨1765972670817166,[0, 9, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8381984190196318,[2, 7, 1, 3, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3970074176301789,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨57939563000612661,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4046 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c3698,c3789,c3952,c3954,c3987,c3989,c3990,c4046]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3698,t3698,c3698.box),(f3789,t3789,c3789.box),(f3952,t3952,c3952.box),(f3954,t3954,c3954.box),(f3987,t3987,c3987.box),(f3989,t3989,c3989.box),(f3990,t3990,c3990.box),(f4046,t4046,c4046.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3698 : FifthStrict.CornerKernel.rawCheck f3698 t3698 c3698.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3698 : StrictCut c3698 := physical c3698 f3698 t3698 check3698
theorem check3789 : FifthStrict.CornerKernel.rawCheck f3789 t3789 c3789.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3789 : StrictCut c3789 := physical c3789 f3789 t3789 check3789
theorem check3952 : FifthStrict.CornerKernel.rawCheck f3952 t3952 c3952.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3952 : StrictCut c3952 := physical c3952 f3952 t3952 check3952
theorem check3954 : FifthStrict.CornerKernel.rawCheck f3954 t3954 c3954.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3954 : StrictCut c3954 := physical c3954 f3954 t3954 check3954
theorem check3987 : FifthStrict.CornerKernel.rawCheck f3987 t3987 c3987.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3987 : StrictCut c3987 := physical c3987 f3987 t3987 check3987
theorem check3989 : FifthStrict.CornerKernel.rawCheck f3989 t3989 c3989.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3989 : StrictCut c3989 := physical c3989 f3989 t3989 check3989
theorem check3990 : FifthStrict.CornerKernel.rawCheck f3990 t3990 c3990.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3990 : StrictCut c3990 := physical c3990 f3990 t3990 check3990
theorem check4046 : FifthStrict.CornerKernel.rawCheck f4046 t4046 c4046.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4046 : StrictCut c4046 := physical c4046 f4046 t4046 check4046
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3698
  · exact area3789
  · exact area3952
  · exact area3954
  · exact area3987
  · exact area3989
  · exact area3990
  · exact area4046
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0087
