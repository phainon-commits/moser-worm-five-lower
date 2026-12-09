import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0339
def c20466 : Cut := ⟨20466,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]⟩
def f20466 : AnnotatedLeaf := [⟨⟨11295815754474230,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9040863130564494,[0, 2, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6407866175821842,[0, 9, 6, 2, 1, 8, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨45313048977067369,[0, 2, 1, 3, 4, 5]⟩,.terminal⟩]
def t20466 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def c20473 : Cut := ⟨20473,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,8159090380113834),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f20473 : AnnotatedLeaf := [⟨⟨5068487925002940,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24532931427862418,[0, 9, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19533584925997549,[0, 9, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22922589759065027,[0, 6, 2, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t20473 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c20484 : Cut := ⟨20484,[(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f20484 : AnnotatedLeaf := [⟨⟨27636698032234951,[0, 9, 6, 2, 10, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18887581769509677,[0, 9, 6, 2, 10, 3, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19785514939591953,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5747799296591353,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20484 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c20494 : Cut := ⟨20494,[(66026219018932111,67205258644270184),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-12916323731298583,-10824677684970152),(1359848396685639,4079545190056917),(-4305441243766195,0)]⟩
def f20494 : AnnotatedLeaf := [⟨⟨15133552746189077,[0, 9, 7, 8, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13497483489926923,[0, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14331927721874254,[0, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29094630079937680,[0, 9, 7, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t20494 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done .done) .done)
def c20524 : Cut := ⟨20524,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(15978218661056259,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-11839963420357035),(2719696793371278,3059658892542687),(-2152720621883098,-1614540466412324)]⟩
def f20524 : AnnotatedLeaf := [⟨⟨9233206592171053,[0, 9, 7, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨352016550675603,[0, 7, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨10843348949663535,[0, 6, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨51629021945417743,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩]
def t20524 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
def c20613 : Cut := ⟨20613,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-6458161865649292,-2152720621883098)]⟩
def f20613 : AnnotatedLeaf := [⟨⟨19804502043563353,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7041376071838731,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31049690049113125,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14162025873412725,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t20613 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c20628 : Cut := ⟨20628,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5426630025110619,0),(-3229080932824647,-1076360310941549)]⟩
def f20628 : AnnotatedLeaf := [⟨⟨3703597847378538,[0, 9, 6, 2, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15593712212154579,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35481320388479710,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17278963589915107,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t20628 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done .done))
def c20636 : Cut := ⟨20636,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4248280116143728,-680163159339047)]⟩
def f20636 : AnnotatedLeaf := [⟨⟨26906590700510896,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4783565218442404,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22640771185251765,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17726666933722869,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t20636 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) .done .done))
def cuts : List Cut := [c20466,c20473,c20484,c20494,c20524,c20613,c20628,c20636]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20466,t20466,c20466.box),(f20473,t20473,c20473.box),(f20484,t20484,c20484.box),(f20494,t20494,c20494.box),(f20524,t20524,c20524.box),(f20613,t20613,c20613.box),(f20628,t20628,c20628.box),(f20636,t20636,c20636.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20466 : FifthStrict.CornerKernel.rawCheck f20466 t20466 c20466.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20466 : StrictCut c20466 := physical c20466 f20466 t20466 check20466
theorem check20473 : FifthStrict.CornerKernel.rawCheck f20473 t20473 c20473.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20473 : StrictCut c20473 := physical c20473 f20473 t20473 check20473
theorem check20484 : FifthStrict.CornerKernel.rawCheck f20484 t20484 c20484.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20484 : StrictCut c20484 := physical c20484 f20484 t20484 check20484
theorem check20494 : FifthStrict.CornerKernel.rawCheck f20494 t20494 c20494.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20494 : StrictCut c20494 := physical c20494 f20494 t20494 check20494
theorem check20524 : FifthStrict.CornerKernel.rawCheck f20524 t20524 c20524.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20524 : StrictCut c20524 := physical c20524 f20524 t20524 check20524
theorem check20613 : FifthStrict.CornerKernel.rawCheck f20613 t20613 c20613.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20613 : StrictCut c20613 := physical c20613 f20613 t20613 check20613
theorem check20628 : FifthStrict.CornerKernel.rawCheck f20628 t20628 c20628.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20628 : StrictCut c20628 := physical c20628 f20628 t20628 check20628
theorem check20636 : FifthStrict.CornerKernel.rawCheck f20636 t20636 c20636.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20636 : StrictCut c20636 := physical c20636 f20636 t20636 check20636
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20466
  · exact area20473
  · exact area20484
  · exact area20494
  · exact area20524
  · exact area20613
  · exact area20628
  · exact area20636
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0339
