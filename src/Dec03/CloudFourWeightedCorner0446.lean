import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0446
def c2807 : Cut := ⟨2807,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-1211181510538392)]⟩
def f2807 : AnnotatedLeaf := [⟨⟨56528448688216783,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15529145349711152,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2807 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (2,1) .done .done)) .done)
def c3176 : Cut := ⟨3176,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3176 : AnnotatedLeaf := [⟨⟨14824149125854001,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨57233444912073934,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t3176 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) (.branch (1,1) .done .done) .done))
def c3269 : Cut := ⟨3269,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f3269 : AnnotatedLeaf := [⟨⟨18973720498286526,[0, 9, 1, 3, 4, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨53083873539641409,[0, 9, 8, 10, 1, 3, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t3269 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) (.branch (0,1) .done .done) .done))
def c3520 : Cut := ⟨3520,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f3520 : AnnotatedLeaf := [⟨⟨4831584466383308,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨67226009571544627,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t3520 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,3) .done .done) .done) .done)
def c3577 : Cut := ⟨3577,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f3577 : AnnotatedLeaf := [⟨⟨38303835262611259,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33753758775316676,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t3577 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))
def c3583 : Cut := ⟨3583,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f3583 : AnnotatedLeaf := [⟨⟨38303835262611259,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33753758775316676,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t3583 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))
def c3589 : Cut := ⟨3589,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f3589 : AnnotatedLeaf := [⟨⟨20327413194857490,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨51730180843070445,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t3589 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (2,1) .done .done) .done))
def c3913 : Cut := ⟨3913,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3913 : AnnotatedLeaf := [⟨⟨44225883224298814,[0, 9, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27831710813629121,[2, 1, 8, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩]
def t3913 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (2,0) .done .done) .done) .done)
def cuts : List Cut := [c2807,c3176,c3269,c3520,c3577,c3583,c3589,c3913]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2807,t2807,c2807.box),(f3176,t3176,c3176.box),(f3269,t3269,c3269.box),(f3520,t3520,c3520.box),(f3577,t3577,c3577.box),(f3583,t3583,c3583.box),(f3589,t3589,c3589.box),(f3913,t3913,c3913.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2807 : FifthStrict.CornerKernel.rawCheck f2807 t2807 c2807.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2807 : StrictCut c2807 := physical c2807 f2807 t2807 check2807
theorem check3176 : FifthStrict.CornerKernel.rawCheck f3176 t3176 c3176.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3176 : StrictCut c3176 := physical c3176 f3176 t3176 check3176
theorem check3269 : FifthStrict.CornerKernel.rawCheck f3269 t3269 c3269.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3269 : StrictCut c3269 := physical c3269 f3269 t3269 check3269
theorem check3520 : FifthStrict.CornerKernel.rawCheck f3520 t3520 c3520.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3520 : StrictCut c3520 := physical c3520 f3520 t3520 check3520
theorem check3577 : FifthStrict.CornerKernel.rawCheck f3577 t3577 c3577.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3577 : StrictCut c3577 := physical c3577 f3577 t3577 check3577
theorem check3583 : FifthStrict.CornerKernel.rawCheck f3583 t3583 c3583.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3583 : StrictCut c3583 := physical c3583 f3583 t3583 check3583
theorem check3589 : FifthStrict.CornerKernel.rawCheck f3589 t3589 c3589.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3589 : StrictCut c3589 := physical c3589 f3589 t3589 check3589
theorem check3913 : FifthStrict.CornerKernel.rawCheck f3913 t3913 c3913.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3913 : StrictCut c3913 := physical c3913 f3913 t3913 check3913
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2807
  · exact area3176
  · exact area3269
  · exact area3520
  · exact area3577
  · exact area3583
  · exact area3589
  · exact area3913
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0446
