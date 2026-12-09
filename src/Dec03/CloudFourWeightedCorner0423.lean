import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0423
def c27132 : Cut := ⟨27132,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-13598483966856393,-12918559768513574),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,0)]⟩
def f27132 : AnnotatedLeaf := [⟨⟨21314775243460388,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3398030626570485,[0, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8549264669776269,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4891036016689865,[0, 6, 2, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨24422676704218668,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9481810777212258,[0, 9, 6, 2, 7, 1, 11, 3, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t27132 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
def c27149 : Cut := ⟨27149,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f27149 : AnnotatedLeaf := [⟨⟨15434089565729703,[6, 2, 7, 1, 11, 3, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3113891176205088,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7796409233111007,[6, 2, 7, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨26581199403573699,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13401608424598746,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨5730396234709689,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t27149 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) .done .done))
def c27199 : Cut := ⟨27199,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f27199 : AnnotatedLeaf := [⟨⟨26853746038891238,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4637594691289289,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23809530445793750,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4895058564714497,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10472757485418518,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1388906811820642,[2, 1, 12, 0, 6]⟩,.terminal⟩]
def t27199 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) .done .done))
def c27239 : Cut := ⟨27239,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-2719696793371279,0),(-5381801554707744,-5112711476972357),(-5439393586742557,-2719696793371279),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f27239 : AnnotatedLeaf := [⟨⟨16992843780406646,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨6693664752575760,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1600982615522287,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6265593212052886,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12078166382774199,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨28426343294596155,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t27239 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done .done) .done)
def c27316 : Cut := ⟨27316,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-5439393586742557,-1359848396685640),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f27316 : AnnotatedLeaf := [⟨⟨341824436696519,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9944381475719787,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨13565378330254764,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11712570494014371,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9942899611298397,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26550539689944095,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t27316 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def c27436 : Cut := ⟨27436,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27436 : AnnotatedLeaf := [⟨⟨12387245026415550,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4754477220270390,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24969355908791028,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9871293890432681,[0, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2695300830218609,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17379921161799675,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27436 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c27441 : Cut := ⟨27441,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(2719696793371278,10878787173485113),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-2152720621883098,0)]⟩
def f27441 : AnnotatedLeaf := [⟨⟨17236290111461869,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨12458940374469309,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨5356918693035240,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15289142961844694,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16074995443531516,[0, 6, 2, 7, 1, 8, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨5641306453585304,[0, 2, 7, 10, 11, 5]⟩,.terminal⟩]
def t27441 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done .done) .done)
def c27465 : Cut := ⟨27465,[(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(0,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27465 : AnnotatedLeaf := [⟨⟨25674726183618830,[0, 9, 6, 2, 7, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3797973836314235,[0, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8056674345246975,[0, 9, 2, 7, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨24356774558093836,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10093381880441038,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨78063234213019,[0, 9, 2, 7, 3, 8, 5]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩]
def t27465 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done .done) .done)
def cuts : List Cut := [c27132,c27149,c27199,c27239,c27316,c27436,c27441,c27465]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27132,t27132,c27132.box),(f27149,t27149,c27149.box),(f27199,t27199,c27199.box),(f27239,t27239,c27239.box),(f27316,t27316,c27316.box),(f27436,t27436,c27436.box),(f27441,t27441,c27441.box),(f27465,t27465,c27465.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27132 : FifthStrict.CornerKernel.rawCheck f27132 t27132 c27132.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27132 : StrictCut c27132 := physical c27132 f27132 t27132 check27132
theorem check27149 : FifthStrict.CornerKernel.rawCheck f27149 t27149 c27149.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27149 : StrictCut c27149 := physical c27149 f27149 t27149 check27149
theorem check27199 : FifthStrict.CornerKernel.rawCheck f27199 t27199 c27199.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27199 : StrictCut c27199 := physical c27199 f27199 t27199 check27199
theorem check27239 : FifthStrict.CornerKernel.rawCheck f27239 t27239 c27239.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27239 : StrictCut c27239 := physical c27239 f27239 t27239 check27239
theorem check27316 : FifthStrict.CornerKernel.rawCheck f27316 t27316 c27316.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27316 : StrictCut c27316 := physical c27316 f27316 t27316 check27316
theorem check27436 : FifthStrict.CornerKernel.rawCheck f27436 t27436 c27436.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27436 : StrictCut c27436 := physical c27436 f27436 t27436 check27436
theorem check27441 : FifthStrict.CornerKernel.rawCheck f27441 t27441 c27441.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27441 : StrictCut c27441 := physical c27441 f27441 t27441 check27441
theorem check27465 : FifthStrict.CornerKernel.rawCheck f27465 t27465 c27465.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27465 : StrictCut c27465 := physical c27465 f27465 t27465 check27465
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27132
  · exact area27149
  · exact area27199
  · exact area27239
  · exact area27316
  · exact area27436
  · exact area27441
  · exact area27465
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0423
