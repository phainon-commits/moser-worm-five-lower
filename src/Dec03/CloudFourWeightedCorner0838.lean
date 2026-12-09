import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0838
def c13159 : Cut := ⟨13159,[(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(0,7074237752028440),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f13159 : AnnotatedLeaf := [⟨⟨21029641016979657,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4310564894679696,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31754883462850275,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14962504663418307,[0, 9, 6, 2, 7, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t13159 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (0,1) .done (.branch (1,3) .done (.branch (2,0) .done .done))) .done))
def c13411 : Cut := ⟨13411,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f13411 : AnnotatedLeaf := [⟨⟨32821422859882495,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17103844235631182,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1049981466916143,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨21082345475498113,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def t13411 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,1) .done (.branch (0,3) .done (.branch (0,1) .done .done))) .done))
def c15361 : Cut := ⟨15361,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,14148475504056880),(-10878787173485114,-8159090380113836),(-12781821746843327,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f15361 : AnnotatedLeaf := [⟨⟨2970799061849383,[0, 6, 2, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨39162907483998505,[0, 6, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨15826549738447803,[0, 6, 2, 7, 1, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨14097337753632244,[0, 6, 2, 7, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t15361 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (1,1) (.branch (0,1) .done .done) (.branch (0,1) .done .done)) .done))
def c15380 : Cut := ⟨15380,[(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f15380 : AnnotatedLeaf := [⟨⟨24893191583460499,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8470943821193620,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2555331473260394,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36138127160013421,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t15380 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) (.branch (0,1) .done (.branch (1,1) .done (.branch (0,0) .done .done))) .done))
def c15492 : Cut := ⟨15492,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,8159090380113834),(-8610882487532389,-2152720621883098),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15492 : AnnotatedLeaf := [⟨⟨5013049411292031,[0, 9, 2, 7, 1, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6599908952954684,[0, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13794867932207509,[0, 6, 2, 1, 3, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨46649767741473710,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t15492 : CornerProof.Search := (.branch (1,3) (.branch (2,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (2,3) .done .done) .done))) .done)
def c15740 : Cut := ⟨15740,[(63668139768255964,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f15740 : AnnotatedLeaf := [⟨⟨10622344500540075,[0, 9, 7, 8, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨9154928275273038,[0, 9, 7, 2, 10, 3, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨29009932243905843,[0, 9, 7, 8, 10, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨23270389018208979,[0, 9, 7, 2, 10, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t15740 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) (.branch (1,1) .done (.branch (2,3) .done .done)) .done) .done))
def c16226 : Cut := ⟨16226,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-8610882487532389,-8072702332061615),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f16226 : AnnotatedLeaf := [⟨⟨23901696168139893,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15172287666113400,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22636237059985108,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10347373143689533,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t16226 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (2,3) .done .done)))) .done)
def c16588 : Cut := ⟨16588,[(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f16588 : AnnotatedLeaf := [⟨⟨11094548362621752,[0, 2, 10, 1, 11, 5, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30034602760340224,[0, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7960713589942004,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22967729325023954,[0, 2, 8, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t16588 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) .done (.branch (1,0) (.branch (2,0) .done .done) .done))))
def cuts : List Cut := [c13159,c13411,c15361,c15380,c15492,c15740,c16226,c16588]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13159,t13159,c13159.box),(f13411,t13411,c13411.box),(f15361,t15361,c15361.box),(f15380,t15380,c15380.box),(f15492,t15492,c15492.box),(f15740,t15740,c15740.box),(f16226,t16226,c16226.box),(f16588,t16588,c16588.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13159 : FifthStrict.CornerKernel.rawCheck f13159 t13159 c13159.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13159 : StrictCut c13159 := physical c13159 f13159 t13159 check13159
theorem check13411 : FifthStrict.CornerKernel.rawCheck f13411 t13411 c13411.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13411 : StrictCut c13411 := physical c13411 f13411 t13411 check13411
theorem check15361 : FifthStrict.CornerKernel.rawCheck f15361 t15361 c15361.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15361 : StrictCut c15361 := physical c15361 f15361 t15361 check15361
theorem check15380 : FifthStrict.CornerKernel.rawCheck f15380 t15380 c15380.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15380 : StrictCut c15380 := physical c15380 f15380 t15380 check15380
theorem check15492 : FifthStrict.CornerKernel.rawCheck f15492 t15492 c15492.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15492 : StrictCut c15492 := physical c15492 f15492 t15492 check15492
theorem check15740 : FifthStrict.CornerKernel.rawCheck f15740 t15740 c15740.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15740 : StrictCut c15740 := physical c15740 f15740 t15740 check15740
theorem check16226 : FifthStrict.CornerKernel.rawCheck f16226 t16226 c16226.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16226 : StrictCut c16226 := physical c16226 f16226 t16226 check16226
theorem check16588 : FifthStrict.CornerKernel.rawCheck f16588 t16588 c16588.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16588 : StrictCut c16588 := physical c16588 f16588 t16588 check16588
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13159
  · exact area13411
  · exact area15361
  · exact area15380
  · exact area15492
  · exact area15740
  · exact area16226
  · exact area16588
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0838
