import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0595
def c30049 : Cut := ⟨30049,[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f30049 : AnnotatedLeaf := [⟨⟨8169702013757424,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨236144553107712,[6, 2, 7, 10, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨17283196668055495,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨26699769814275139,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19668780988732163,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t30049 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done))
def c30050 : Cut := ⟨30050,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f30050 : AnnotatedLeaf := [⟨⟨4340674808836680,[2, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19736660591673518,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11048111411556650,[6, 2, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13271535230716714,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23660611995144371,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30050 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done))
def c30055 : Cut := ⟨30055,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f30055 : AnnotatedLeaf := [⟨⟨6938168058893969,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20330879545749564,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨5317420189422501,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13031622379974353,[0, 9, 6, 2, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26439503863887547,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30055 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) .done .done)))
def c30058 : Cut := ⟨30058,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,0),(-3229080932824647,-1076360310941549)]⟩
def f30058 : AnnotatedLeaf := [⟨⟨8830578588933672,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16562112344788166,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1059606558980153,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20442676141549914,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25162620403676030,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30058 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)
def c30186 : Cut := ⟨30186,[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(-5439393586742557,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f30186 : AnnotatedLeaf := [⟨⟨10579145025586469,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨12195627874887196,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4021447778064870,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19633205486404087,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25628167872985312,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t30186 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done (.branch (1,1) .done .done)))
def c30203 : Cut := ⟨30203,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-8341792409797002),(-5439393586742557,-2719696793371279),(-10494513031680099,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]⟩
def f30203 : AnnotatedLeaf := [⟨⟨3590722937263852,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23142733225763266,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15214924375850712,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15253112594847805,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14856100904202299,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30203 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) (.branch (1,0) .done .done) .done))
def c30208 : Cut := ⟨30208,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]⟩
def f30208 : AnnotatedLeaf := [⟨⟨3590722937263852,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23142733225763266,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15214924375850712,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15253112594847805,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14856100904202299,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30208 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) (.branch (2,1) .done .done) .done))
def c30296 : Cut := ⟨30296,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,14148475504056880),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f30296 : AnnotatedLeaf := [⟨⟨7687512986754723,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨16605733218534672,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14222311274197488,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17626102328950554,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15915934229490497,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t30296 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (2,2) .done .done) .done))
def cuts : List Cut := [c30049,c30050,c30055,c30058,c30186,c30203,c30208,c30296]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30049,t30049,c30049.box),(f30050,t30050,c30050.box),(f30055,t30055,c30055.box),(f30058,t30058,c30058.box),(f30186,t30186,c30186.box),(f30203,t30203,c30203.box),(f30208,t30208,c30208.box),(f30296,t30296,c30296.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30049 : FifthStrict.CornerKernel.rawCheck f30049 t30049 c30049.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30049 : StrictCut c30049 := physical c30049 f30049 t30049 check30049
theorem check30050 : FifthStrict.CornerKernel.rawCheck f30050 t30050 c30050.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30050 : StrictCut c30050 := physical c30050 f30050 t30050 check30050
theorem check30055 : FifthStrict.CornerKernel.rawCheck f30055 t30055 c30055.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30055 : StrictCut c30055 := physical c30055 f30055 t30055 check30055
theorem check30058 : FifthStrict.CornerKernel.rawCheck f30058 t30058 c30058.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30058 : StrictCut c30058 := physical c30058 f30058 t30058 check30058
theorem check30186 : FifthStrict.CornerKernel.rawCheck f30186 t30186 c30186.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30186 : StrictCut c30186 := physical c30186 f30186 t30186 check30186
theorem check30203 : FifthStrict.CornerKernel.rawCheck f30203 t30203 c30203.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30203 : StrictCut c30203 := physical c30203 f30203 t30203 check30203
theorem check30208 : FifthStrict.CornerKernel.rawCheck f30208 t30208 c30208.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30208 : StrictCut c30208 := physical c30208 f30208 t30208 check30208
theorem check30296 : FifthStrict.CornerKernel.rawCheck f30296 t30296 c30296.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30296 : StrictCut c30296 := physical c30296 f30296 t30296 check30296
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30049
  · exact area30050
  · exact area30055
  · exact area30058
  · exact area30186
  · exact area30203
  · exact area30208
  · exact area30296
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0595
