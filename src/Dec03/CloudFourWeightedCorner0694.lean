import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0694
def c2723 : Cut := ⟨2723,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(-14958332363542032,-14278408165199213),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-6458161865649292,-2152720621883098)]⟩
def f2723 : AnnotatedLeaf := [⟨⟨17557535781228575,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36382920822271633,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6767171922539284,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11349965511888442,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t2723 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (1,0) .done .done) .done)))
def c2878 : Cut := ⟨2878,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f2878 : AnnotatedLeaf := [⟨⟨40001509984360936,[0, 6, 2, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨22128337856136655,[0, 6, 2, 1, 3, 8, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨6586694749716328,[0, 6, 2, 1, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨3341051447714015,[0, 6, 2, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t2878 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,1) (.branch (1,3) .done .done) .done) .done))
def c2914 : Cut := ⟨2914,[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(10878787173485113,14958332363542030),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f2914 : AnnotatedLeaf := [⟨⟨10693581513390680,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2570623396877890,[0, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18463449924774754,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨40329939202884610,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t2914 : CornerProof.Search := (.branch (0,0) (.branch (2,1) (.branch (1,0) .done (.branch (2,0) .done .done)) .done) .done)
def c3257 : Cut := ⟨3257,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f3257 : AnnotatedLeaf := [⟨⟨16619578796998684,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6310852364429734,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨47031425832327178,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨2095737044172339,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t3257 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (1,0) .done (.branch (1,3) .done .done)) .done) .done)
def c3260 : Cut := ⟨3260,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3260 : AnnotatedLeaf := [⟨⟨295188689777578,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22419777150995320,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨34143699238086457,[0, 9, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15198928959068579,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t3260 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,1) .done (.branch (0,3) .done .done)) .done))
def c3271 : Cut := ⟨3271,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f3271 : AnnotatedLeaf := [⟨⟨15355835970709072,[0, 1, 3, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨41318259114073374,[0, 9, 8, 1, 3, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10577733078188174,[0, 8, 5, 1, 3, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4805765874957314,[0, 9, 8, 5, 1, 3, 11, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t3271 : CornerProof.Search := (.branch (0,0) (.branch (0,1) (.branch (1,0) .done (.branch (1,1) .done .done)) .done) .done)
def c3341 : Cut := ⟨3341,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f3341 : AnnotatedLeaf := [⟨⟨13446951372776102,[0, 6, 2, 7, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨4770361879760125,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨42814353673231735,[2, 7, 10, 1, 8, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨11025927112159972,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t3341 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,3) (.branch (0,3) .done .done) .done) .done))
def c3395 : Cut := ⟨3395,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f3395 : AnnotatedLeaf := [⟨⟨56464898574018943,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6670591111637616,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2809015928176179,[0, 6, 2, 7, 10, 1, 3, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6113088424095195,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3395 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (2,1) .done (.branch (1,0) .done .done)) .done) .done)
def cuts : List Cut := [c2723,c2878,c2914,c3257,c3260,c3271,c3341,c3395]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2723,t2723,c2723.box),(f2878,t2878,c2878.box),(f2914,t2914,c2914.box),(f3257,t3257,c3257.box),(f3260,t3260,c3260.box),(f3271,t3271,c3271.box),(f3341,t3341,c3341.box),(f3395,t3395,c3395.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2723 : FifthStrict.CornerKernel.rawCheck f2723 t2723 c2723.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2723 : StrictCut c2723 := physical c2723 f2723 t2723 check2723
theorem check2878 : FifthStrict.CornerKernel.rawCheck f2878 t2878 c2878.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2878 : StrictCut c2878 := physical c2878 f2878 t2878 check2878
theorem check2914 : FifthStrict.CornerKernel.rawCheck f2914 t2914 c2914.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2914 : StrictCut c2914 := physical c2914 f2914 t2914 check2914
theorem check3257 : FifthStrict.CornerKernel.rawCheck f3257 t3257 c3257.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3257 : StrictCut c3257 := physical c3257 f3257 t3257 check3257
theorem check3260 : FifthStrict.CornerKernel.rawCheck f3260 t3260 c3260.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3260 : StrictCut c3260 := physical c3260 f3260 t3260 check3260
theorem check3271 : FifthStrict.CornerKernel.rawCheck f3271 t3271 c3271.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3271 : StrictCut c3271 := physical c3271 f3271 t3271 check3271
theorem check3341 : FifthStrict.CornerKernel.rawCheck f3341 t3341 c3341.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3341 : StrictCut c3341 := physical c3341 f3341 t3341 check3341
theorem check3395 : FifthStrict.CornerKernel.rawCheck f3395 t3395 c3395.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3395 : StrictCut c3395 := physical c3395 f3395 t3395 check3395
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2723
  · exact area2878
  · exact area2914
  · exact area3257
  · exact area3260
  · exact area3271
  · exact area3341
  · exact area3395
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0694
