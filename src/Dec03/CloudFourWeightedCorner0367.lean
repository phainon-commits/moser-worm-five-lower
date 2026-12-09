import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0367
def c3227 : Cut := ⟨3227,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3227 : AnnotatedLeaf := [⟨⟨2421457617407698,[0, 9, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17501889520405567,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 2 6 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19985915251119557,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20674136250911896,[0, 9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11474195398083215,[0, 9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t3227 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done .done) .done)
def c3233 : Cut := ⟨3233,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3233 : AnnotatedLeaf := [⟨⟨2970616323790903,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13256583869686132,[0, 9, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25142614358429960,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7622854266472609,[0, 9, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23064925219548330,[0, 9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t3233 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done .done) .done)
def c3244 : Cut := ⟨3244,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f3244 : AnnotatedLeaf := [⟨⟨7974654204397897,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25732732160798659,[0, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17928992516449913,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2390770951847153,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18030444204434311,[0, 8, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t3244 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c3251 : Cut := ⟨3251,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f3251 : AnnotatedLeaf := [⟨⟨7974654204397897,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25732732160798659,[0, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17928992516449913,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2390770951847153,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18030444204434311,[0, 8, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t3251 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c3459 : Cut := ⟨3459,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f3459 : AnnotatedLeaf := [⟨⟨9502414709478681,[6, 2, 7, 10, 1, 11, 12, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3196085976687460,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33103889565259895,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨18772838337627591,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7482365448874306,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t3459 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done .done))
def c3493 : Cut := ⟨3493,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f3493 : AnnotatedLeaf := [⟨⟨7575307055471376,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19986887432191429,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6777694053873384,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14286244720509365,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23431460775882379,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t3493 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done .done))
def c3513 : Cut := ⟨3513,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f3513 : AnnotatedLeaf := [⟨⟨7142560714481076,[0, 6, 2, 1, 11, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9478288457900496,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14661567233750887,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27888269827995807,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12886907803799667,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t3513 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) .done .done))
def c3626 : Cut := ⟨3626,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f3626 : AnnotatedLeaf := [⟨⟨13776593680237332,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨149276673387515,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨36908230013387122,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7804436008936832,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13419057661979131,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t3626 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done .done) .done)
def cuts : List Cut := [c3227,c3233,c3244,c3251,c3459,c3493,c3513,c3626]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3227,t3227,c3227.box),(f3233,t3233,c3233.box),(f3244,t3244,c3244.box),(f3251,t3251,c3251.box),(f3459,t3459,c3459.box),(f3493,t3493,c3493.box),(f3513,t3513,c3513.box),(f3626,t3626,c3626.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3227 : FifthStrict.CornerKernel.rawCheck f3227 t3227 c3227.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3227 : StrictCut c3227 := physical c3227 f3227 t3227 check3227
theorem check3233 : FifthStrict.CornerKernel.rawCheck f3233 t3233 c3233.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3233 : StrictCut c3233 := physical c3233 f3233 t3233 check3233
theorem check3244 : FifthStrict.CornerKernel.rawCheck f3244 t3244 c3244.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3244 : StrictCut c3244 := physical c3244 f3244 t3244 check3244
theorem check3251 : FifthStrict.CornerKernel.rawCheck f3251 t3251 c3251.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3251 : StrictCut c3251 := physical c3251 f3251 t3251 check3251
theorem check3459 : FifthStrict.CornerKernel.rawCheck f3459 t3459 c3459.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3459 : StrictCut c3459 := physical c3459 f3459 t3459 check3459
theorem check3493 : FifthStrict.CornerKernel.rawCheck f3493 t3493 c3493.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3493 : StrictCut c3493 := physical c3493 f3493 t3493 check3493
theorem check3513 : FifthStrict.CornerKernel.rawCheck f3513 t3513 c3513.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3513 : StrictCut c3513 := physical c3513 f3513 t3513 check3513
theorem check3626 : FifthStrict.CornerKernel.rawCheck f3626 t3626 c3626.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3626 : StrictCut c3626 := physical c3626 f3626 t3626 check3626
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3227
  · exact area3233
  · exact area3244
  · exact area3251
  · exact area3459
  · exact area3493
  · exact area3513
  · exact area3626
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0367
