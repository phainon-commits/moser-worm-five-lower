import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0257
def c3963 : Cut := ⟨3963,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3963 : AnnotatedLeaf := [⟨⟨2386201563640995,[0, 6, 2, 7, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31579957960948201,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 3 true) .terminal .terminal))⟩,⟨⟨38091434513338738,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 3 true) .terminal .terminal))⟩]
def t3963 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c4083 : Cut := ⟨4083,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4083 : AnnotatedLeaf := [⟨⟨47842695214159749,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1566462773412626,[4, 0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22648436050355560,[4, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t4083 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c4197 : Cut := ⟨4197,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f4197 : AnnotatedLeaf := [⟨⟨23166496162952312,[6, 2, 7, 10, 1, 12, 0]⟩,.terminal⟩,⟨⟨28159904115261486,[9, 6, 2, 10, 1, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20731193759714137,[2, 7, 1, 8, 4, 9, 6]⟩,(.rotate 6 .terminal)⟩]
def t4197 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c4207 : Cut := ⟨4207,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4207 : AnnotatedLeaf := [⟨⟨26641412026188485,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2732579754436537,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨42683602257302913,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4207 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done .done))
def c4209 : Cut := ⟨4209,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f4209 : AnnotatedLeaf := [⟨⟨38048476191765363,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17729959515698171,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16279158330464400,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4209 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done .done))
def c4504 : Cut := ⟨4504,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f4504 : AnnotatedLeaf := [⟨⟨5137874282178650,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17146933685206480,[2, 7, 1, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨49772786070542805,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4504 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c4652 : Cut := ⟨4652,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-11032693187150874,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4652 : AnnotatedLeaf := [⟨⟨2702477985460047,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨40994960900653490,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28360155151814398,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t4652 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done .done) .done)
def c4755 : Cut := ⟨4755,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f4755 : AnnotatedLeaf := [⟨⟨22841027286892928,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18065670802289295,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31150895948745712,[0, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.rotate 1 .terminal)⟩]
def t4755 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done .done) .done)
def cuts : List Cut := [c3963,c4083,c4197,c4207,c4209,c4504,c4652,c4755]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3963,t3963,c3963.box),(f4083,t4083,c4083.box),(f4197,t4197,c4197.box),(f4207,t4207,c4207.box),(f4209,t4209,c4209.box),(f4504,t4504,c4504.box),(f4652,t4652,c4652.box),(f4755,t4755,c4755.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3963 : FifthStrict.CornerKernel.rawCheck f3963 t3963 c3963.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3963 : StrictCut c3963 := physical c3963 f3963 t3963 check3963
theorem check4083 : FifthStrict.CornerKernel.rawCheck f4083 t4083 c4083.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4083 : StrictCut c4083 := physical c4083 f4083 t4083 check4083
theorem check4197 : FifthStrict.CornerKernel.rawCheck f4197 t4197 c4197.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4197 : StrictCut c4197 := physical c4197 f4197 t4197 check4197
theorem check4207 : FifthStrict.CornerKernel.rawCheck f4207 t4207 c4207.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4207 : StrictCut c4207 := physical c4207 f4207 t4207 check4207
theorem check4209 : FifthStrict.CornerKernel.rawCheck f4209 t4209 c4209.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4209 : StrictCut c4209 := physical c4209 f4209 t4209 check4209
theorem check4504 : FifthStrict.CornerKernel.rawCheck f4504 t4504 c4504.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4504 : StrictCut c4504 := physical c4504 f4504 t4504 check4504
theorem check4652 : FifthStrict.CornerKernel.rawCheck f4652 t4652 c4652.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4652 : StrictCut c4652 := physical c4652 f4652 t4652 check4652
theorem check4755 : FifthStrict.CornerKernel.rawCheck f4755 t4755 c4755.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4755 : StrictCut c4755 := physical c4755 f4755 t4755 check4755
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3963
  · exact area4083
  · exact area4197
  · exact area4207
  · exact area4209
  · exact area4504
  · exact area4652
  · exact area4755
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0257
