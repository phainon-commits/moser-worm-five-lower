import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0167
def c25969 : Cut := ⟨25969,[(9432317002704587,14148475504056880),(431528502873734856,452751216129820178),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(12916323731298582,14753715998216065),(-16318180760227671,-10878787173485114),(9609761429332774,16927363586559657),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f25969 : AnnotatedLeaf := [⟨⟨18966728029361086,[4, 12, 9, 6, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10118552246556833,[9, 6, 1, 4, 12]⟩,.terminal⟩,⟨⟨6596163975677345,[9, 10, 1, 7, 8]⟩,.terminal⟩,⟨⟨8408138863046671,[9, 0, 2, 10, 1, 11, 7, 8]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨27968010923286000,[9, 0, 6, 10, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t25969 : CornerProof.Search := (.branch (1,3) .done .done)
def c26017 : Cut := ⟨26017,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,10611356628042660),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f26017 : AnnotatedLeaf := [⟨⟨5429953249290053,[0, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12439389071995533,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.rotate 8 .terminal)⟩,⟨⟨15240154333596776,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6884624431726820,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨32063472951318752,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t26017 : CornerProof.Search := (.branch (2,0) .done .done)
def c26027 : Cut := ⟨26027,[(70742377520284405,75458536021636699),(339563412097365133,360786125353450453),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-12916323731298583,-4305441243766195),(5439393586742556,6799241983428195),(-4305441243766195,0)]⟩
def f26027 : AnnotatedLeaf := [⟨⟨21783278393410744,[0, 6, 2, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12587991515212904,[0, 2, 10, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5843263076513508,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16267807690404165,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15575253362386613,[2, 7, 10, 11, 5, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t26027 : CornerProof.Search := (.branch (0,1) .done .done)
def c26059 : Cut := ⟨26059,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,10611356628042660),(0,679924198342819),(-7877308077764608,-6458161865649292),(-4079545190056918,-3399620991714099),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-3229080932824647,0)]⟩
def f26059 : AnnotatedLeaf := [⟨⟨810194834775378,[0, 6, 2, 10, 1, 3, 8, 5]⟩,.terminal⟩,⟨⟨4761846766585431,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15400821078965550,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨40013900607942218,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11070830749659356,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t26059 : CornerProof.Search := (.branch (2,0) .done .done)
def c26067 : Cut := ⟨26067,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f26067 : AnnotatedLeaf := [⟨⟨18484967366269973,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13818119390775954,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨8385392001605762,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17550315880986035,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13818799398290210,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t26067 : CornerProof.Search := (.branch (1,0) .done .done)
def c26085 : Cut := ⟨26085,[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f26085 : AnnotatedLeaf := [⟨⟨14023063870151427,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6389216720939020,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24475726273107199,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22301599359822193,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4867987813908094,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t26085 : CornerProof.Search := (.branch (0,3) .done .done)
def c26137 : Cut := ⟨26137,[(61310060517579817,63668139768255964),(28296951008113761,42445426512170641),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-11839963420357035,-10763603109415486),(-21757574346970227,-16318180760227671),(-14908038865063334,-11144536300872931),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f26137 : AnnotatedLeaf := [⟨⟨21938150965859650,[4, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6204099687380890,[4, 5, 6, 1, 12]⟩,.terminal⟩,⟨⟨2861341342720355,[2, 1, 11, 7, 12, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7310996493466237,[5, 1, 4, 8]⟩,.terminal⟩,⟨⟨33743005548500802,[5, 6, 10, 1, 7, 4, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t26137 : CornerProof.Search := (.branch (1,3) .done .done)
def c26199 : Cut := ⟨26199,[(61310060517579817,62489100142917890),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-6753032349091599,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,0)]⟩
def f26199 : AnnotatedLeaf := [⟨⟨15740860504942561,[0, 9, 5, 1, 11, 7, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22871293566059085,[0, 2, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8659398145022184,[0, 2, 10, 1, 11, 7, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15111066036181589,[0, 9, 2, 10, 1, 11, 3, 7, 4]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9674975785722514,[0, 9, 8, 2, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t26199 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c25969,c26017,c26027,c26059,c26067,c26085,c26137,c26199]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f25969,t25969,c25969.box),(f26017,t26017,c26017.box),(f26027,t26027,c26027.box),(f26059,t26059,c26059.box),(f26067,t26067,c26067.box),(f26085,t26085,c26085.box),(f26137,t26137,c26137.box),(f26199,t26199,c26199.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check25969 : FifthStrict.CornerKernel.rawCheck f25969 t25969 c25969.box = true := check_of_batch batchCheckOK 0 rfl
theorem area25969 : StrictCut c25969 := physical c25969 f25969 t25969 check25969
theorem check26017 : FifthStrict.CornerKernel.rawCheck f26017 t26017 c26017.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26017 : StrictCut c26017 := physical c26017 f26017 t26017 check26017
theorem check26027 : FifthStrict.CornerKernel.rawCheck f26027 t26027 c26027.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26027 : StrictCut c26027 := physical c26027 f26027 t26027 check26027
theorem check26059 : FifthStrict.CornerKernel.rawCheck f26059 t26059 c26059.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26059 : StrictCut c26059 := physical c26059 f26059 t26059 check26059
theorem check26067 : FifthStrict.CornerKernel.rawCheck f26067 t26067 c26067.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26067 : StrictCut c26067 := physical c26067 f26067 t26067 check26067
theorem check26085 : FifthStrict.CornerKernel.rawCheck f26085 t26085 c26085.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26085 : StrictCut c26085 := physical c26085 f26085 t26085 check26085
theorem check26137 : FifthStrict.CornerKernel.rawCheck f26137 t26137 c26137.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26137 : StrictCut c26137 := physical c26137 f26137 t26137 check26137
theorem check26199 : FifthStrict.CornerKernel.rawCheck f26199 t26199 c26199.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26199 : StrictCut c26199 := physical c26199 f26199 t26199 check26199
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area25969
  · exact area26017
  · exact area26027
  · exact area26059
  · exact area26067
  · exact area26085
  · exact area26137
  · exact area26199
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0167
