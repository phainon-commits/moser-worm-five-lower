import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0581
def c19592 : Cut := ⟨19592,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,14148475504056880),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f19592 : AnnotatedLeaf := [⟨⟨12659879388369002,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6869195452822223,[0, 9, 6, 2, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11535843396435393,[0, 9, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨31756427801204151,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9236247999097165,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t19592 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)
def c19632 : Cut := ⟨19632,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-3229080932824647,-1076360310941549)]⟩
def f19632 : AnnotatedLeaf := [⟨⟨25437045578779011,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2716124970492412,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25963732043597578,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11653894283419663,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨6286797161639270,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩]
def t19632 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (1,0) .done .done)) .done)
def c19635 : Cut := ⟨19635,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f19635 : AnnotatedLeaf := [⟨⟨6250628566637244,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21637785492773413,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5187730632937511,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15172496705193495,[0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23808952640386270,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t19635 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c19844 : Cut := ⟨19844,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-1076360310941549,0)]⟩
def f19844 : AnnotatedLeaf := [⟨⟨17588477960626808,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9445636423853337,[0, 6, 2, 7, 3, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2885451813685446,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20082393740237691,[2, 7, 1, 11, 5, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨22055634099524651,[0, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t19844 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)
def c19904 : Cut := ⟨19904,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,10611356628042660),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f19904 : AnnotatedLeaf := [⟨⟨11176717942946210,[0, 6, 2, 7, 11, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14260727843710087,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31425949008560520,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7348469684957691,[0, 6, 2, 7, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7845729557753425,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t19904 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done .done) (.branch (2,3) .done .done))
def c19957 : Cut := ⟨19957,[(58951981266903670,60131020892241743),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-2152720621883098,0)]⟩
def f19957 : AnnotatedLeaf := [⟨⟨26118764317458150,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2813655500483500,[0, 9, 8, 2, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨18405451541503711,[0, 9, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨6410027392831,[2, 10, 11, 4, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨24713312651089742,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t19957 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))
def c19958 : Cut := ⟨19958,[(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-2152720621883098,0)]⟩
def f19958 : AnnotatedLeaf := [⟨⟨26118764317458150,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2813655500483500,[0, 9, 8, 2, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨18405451541503711,[0, 9, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨6410027392831,[2, 10, 11, 4, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨24713312651089742,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t19958 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))
def c19959 : Cut := ⟨19959,[(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-5919981710178518,-5381801554707744),(0,5439393586742556),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-2152720621883098,0)]⟩
def f19959 : AnnotatedLeaf := [⟨⟨26118764317458150,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2813655500483500,[0, 9, 8, 2, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨18405451541503711,[0, 9, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨6410027392831,[2, 10, 11, 4, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨24713312651089742,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t19959 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))
def cuts : List Cut := [c19592,c19632,c19635,c19844,c19904,c19957,c19958,c19959]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19592,t19592,c19592.box),(f19632,t19632,c19632.box),(f19635,t19635,c19635.box),(f19844,t19844,c19844.box),(f19904,t19904,c19904.box),(f19957,t19957,c19957.box),(f19958,t19958,c19958.box),(f19959,t19959,c19959.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19592 : FifthStrict.CornerKernel.rawCheck f19592 t19592 c19592.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19592 : StrictCut c19592 := physical c19592 f19592 t19592 check19592
theorem check19632 : FifthStrict.CornerKernel.rawCheck f19632 t19632 c19632.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19632 : StrictCut c19632 := physical c19632 f19632 t19632 check19632
theorem check19635 : FifthStrict.CornerKernel.rawCheck f19635 t19635 c19635.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19635 : StrictCut c19635 := physical c19635 f19635 t19635 check19635
theorem check19844 : FifthStrict.CornerKernel.rawCheck f19844 t19844 c19844.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19844 : StrictCut c19844 := physical c19844 f19844 t19844 check19844
theorem check19904 : FifthStrict.CornerKernel.rawCheck f19904 t19904 c19904.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19904 : StrictCut c19904 := physical c19904 f19904 t19904 check19904
theorem check19957 : FifthStrict.CornerKernel.rawCheck f19957 t19957 c19957.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19957 : StrictCut c19957 := physical c19957 f19957 t19957 check19957
theorem check19958 : FifthStrict.CornerKernel.rawCheck f19958 t19958 c19958.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19958 : StrictCut c19958 := physical c19958 f19958 t19958 check19958
theorem check19959 : FifthStrict.CornerKernel.rawCheck f19959 t19959 c19959.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19959 : StrictCut c19959 := physical c19959 f19959 t19959 check19959
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19592
  · exact area19632
  · exact area19635
  · exact area19844
  · exact area19904
  · exact area19957
  · exact area19958
  · exact area19959
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0581
