import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0103
def c13381 : Cut := ⟨13381,[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(5919981710178516,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,10639989747995301),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]⟩
def f13381 : AnnotatedLeaf := [⟨⟨5011008812286471,[5, 6, 0, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17919989010061461,[5, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨31275652359780120,[5, 0, 2, 7, 10, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨17850943855799882,[4, 12, 2, 7, 1]⟩,.terminal⟩]
def t13381 : CornerProof.Search := (.branch (1,3) .done .done)
def c13384 : Cut := ⟨13384,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f13384 : AnnotatedLeaf := [⟨⟨37316348122025112,[5, 0, 2, 10, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨2997215159650905,[5, 0, 2, 10, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨24550947292056712,[0, 9, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨7193083464195205,[4, 0, 9, 7, 10, 1]⟩,.terminal⟩]
def t13384 : CornerProof.Search := (.branch (2,0) .done .done)
def c13390 : Cut := ⟨13390,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f13390 : AnnotatedLeaf := [⟨⟨22778239397924821,[5, 0, 2, 10, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨26673931041917049,[0, 9, 7, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨12502870299133472,[0, 2, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨10102553298952592,[5, 0, 2, 7, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩]
def t13390 : CornerProof.Search := (.branch (2,0) .done .done)
def c13426 : Cut := ⟨13426,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-10763603109415486,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f13426 : AnnotatedLeaf := [⟨⟨26366052479060181,[2, 7, 1, 8, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨2565176630266357,[2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨30849655326968015,[2, 1, 4, 0, 6]⟩,.terminal⟩,⟨⟨12276709601633382,[2, 7, 1, 5, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t13426 : CornerProof.Search := (.branch (0,0) .done .done)
def c13433 : Cut := ⟨13433,[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f13433 : AnnotatedLeaf := [⟨⟨7112082506818771,[0, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2144388888370478,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2894693917802057,[0, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨59906428724936628,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t13433 : CornerProof.Search := (.branch (0,3) .done .done)
def c15364 : Cut := ⟨15364,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f15364 : AnnotatedLeaf := [⟨⟨24893191583460499,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8470943821193620,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2555331473260394,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36138127160013421,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t15364 : CornerProof.Search := (.branch (1,3) .done .done)
def c15386 : Cut := ⟨15386,[(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f15386 : AnnotatedLeaf := [⟨⟨24893191583460499,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8470943821193620,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2555331473260394,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36138127160013421,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t15386 : CornerProof.Search := (.branch (2,1) .done .done)
def c15417 : Cut := ⟨15417,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f15417 : AnnotatedLeaf := [⟨⟨23275474915253770,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1576006010675877,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32311447055524483,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14894666056473804,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t15417 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c13381,c13384,c13390,c13426,c13433,c15364,c15386,c15417]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13381,t13381,c13381.box),(f13384,t13384,c13384.box),(f13390,t13390,c13390.box),(f13426,t13426,c13426.box),(f13433,t13433,c13433.box),(f15364,t15364,c15364.box),(f15386,t15386,c15386.box),(f15417,t15417,c15417.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13381 : FifthStrict.CornerKernel.rawCheck f13381 t13381 c13381.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13381 : StrictCut c13381 := physical c13381 f13381 t13381 check13381
theorem check13384 : FifthStrict.CornerKernel.rawCheck f13384 t13384 c13384.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13384 : StrictCut c13384 := physical c13384 f13384 t13384 check13384
theorem check13390 : FifthStrict.CornerKernel.rawCheck f13390 t13390 c13390.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13390 : StrictCut c13390 := physical c13390 f13390 t13390 check13390
theorem check13426 : FifthStrict.CornerKernel.rawCheck f13426 t13426 c13426.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13426 : StrictCut c13426 := physical c13426 f13426 t13426 check13426
theorem check13433 : FifthStrict.CornerKernel.rawCheck f13433 t13433 c13433.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13433 : StrictCut c13433 := physical c13433 f13433 t13433 check13433
theorem check15364 : FifthStrict.CornerKernel.rawCheck f15364 t15364 c15364.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15364 : StrictCut c15364 := physical c15364 f15364 t15364 check15364
theorem check15386 : FifthStrict.CornerKernel.rawCheck f15386 t15386 c15386.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15386 : StrictCut c15386 := physical c15386 f15386 t15386 check15386
theorem check15417 : FifthStrict.CornerKernel.rawCheck f15417 t15417 c15417.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15417 : StrictCut c15417 := physical c15417 f15417 t15417 check15417
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13381
  · exact area13384
  · exact area13390
  · exact area13426
  · exact area13433
  · exact area15364
  · exact area15386
  · exact area15417
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0103
