import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0699
def c9122 : Cut := ⟨9122,[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]⟩
def f9122 : AnnotatedLeaf := [⟨⟨1845006088476311,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44767394890572338,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3673999394290327,[0, 5, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21771193664588959,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t9122 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,0) .done .done) .done)) .done)
def c9273 : Cut := ⟨9273,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(0,2719696793371278),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f9273 : AnnotatedLeaf := [⟨⟨26154675372368456,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1642825305857624,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12343880261920367,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31916213097781487,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9273 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done (.branch (2,1) .done (.branch (1,3) .done .done))))
def c9281 : Cut := ⟨9281,[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f9281 : AnnotatedLeaf := [⟨⟨12999004920540710,[7, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨37190327460503308,[0, 9, 6, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18855063618472240,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3013198038411676,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9281 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) (.branch (0,0) (.branch (1,3) .done .done) .done) .done))
def c9328 : Cut := ⟨9328,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f9328 : AnnotatedLeaf := [⟨⟨8271543605484613,[0, 6, 2, 1, 11, 12, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15014079396910300,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18756522408667177,[2, 1, 11, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨30015448626865844,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩]
def t9328 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done)) .done)
def c9641 : Cut := ⟨9641,[(61310060517579817,66026219018932111),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f9641 : AnnotatedLeaf := [⟨⟨5098194321731910,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨5117969159321332,[2, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24508941029381926,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨37332489527492766,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩]
def t9641 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (2,0) (.branch (2,3) .done .done) .done)) .done)
def c9752 : Cut := ⟨9752,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f9752 : AnnotatedLeaf := [⟨⟨20878072356521347,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨14236219758941095,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10276778401215542,[6, 2, 10, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨26666523521249950,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩]
def t9752 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done))
def c10265 : Cut := ⟨10265,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10265 : AnnotatedLeaf := [⟨⟨21357841113055502,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25360628716474571,[0, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9776770756186360,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15562353452211501,[0, 9, 2, 8, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t10265 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done))
def c10300 : Cut := ⟨10300,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f10300 : AnnotatedLeaf := [⟨⟨1793278319617086,[0, 9, 6, 2, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4110570632005060,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22888513889882269,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨43265231196423519,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10300 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (0,3) .done (.branch (1,0) .done .done)) .done))
def cuts : List Cut := [c9122,c9273,c9281,c9328,c9641,c9752,c10265,c10300]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9122,t9122,c9122.box),(f9273,t9273,c9273.box),(f9281,t9281,c9281.box),(f9328,t9328,c9328.box),(f9641,t9641,c9641.box),(f9752,t9752,c9752.box),(f10265,t10265,c10265.box),(f10300,t10300,c10300.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9122 : FifthStrict.CornerKernel.rawCheck f9122 t9122 c9122.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9122 : StrictCut c9122 := physical c9122 f9122 t9122 check9122
theorem check9273 : FifthStrict.CornerKernel.rawCheck f9273 t9273 c9273.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9273 : StrictCut c9273 := physical c9273 f9273 t9273 check9273
theorem check9281 : FifthStrict.CornerKernel.rawCheck f9281 t9281 c9281.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9281 : StrictCut c9281 := physical c9281 f9281 t9281 check9281
theorem check9328 : FifthStrict.CornerKernel.rawCheck f9328 t9328 c9328.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9328 : StrictCut c9328 := physical c9328 f9328 t9328 check9328
theorem check9641 : FifthStrict.CornerKernel.rawCheck f9641 t9641 c9641.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9641 : StrictCut c9641 := physical c9641 f9641 t9641 check9641
theorem check9752 : FifthStrict.CornerKernel.rawCheck f9752 t9752 c9752.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9752 : StrictCut c9752 := physical c9752 f9752 t9752 check9752
theorem check10265 : FifthStrict.CornerKernel.rawCheck f10265 t10265 c10265.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10265 : StrictCut c10265 := physical c10265 f10265 t10265 check10265
theorem check10300 : FifthStrict.CornerKernel.rawCheck f10300 t10300 c10300.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10300 : StrictCut c10300 := physical c10300 f10300 t10300 check10300
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9122
  · exact area9273
  · exact area9281
  · exact area9328
  · exact area9641
  · exact area9752
  · exact area10265
  · exact area10300
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0699
