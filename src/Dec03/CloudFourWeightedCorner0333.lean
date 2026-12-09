import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0333
def c17301 : Cut := ⟨17301,[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(4616637095713733,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]⟩
def f17301 : AnnotatedLeaf := [⟨⟨11252504733648383,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3794311076751693,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨31568378120993482,[0, 9, 8, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25442400106534376,[0, 9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t17301 : CornerProof.Search := (.branch (1,1) (.branch (0,3) .done .done) .done)
def c17340 : Cut := ⟨17340,[(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f17340 : AnnotatedLeaf := [⟨⟨1685597684872222,[8, 1, 11, 4, 0, 9, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29768174778358974,[0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9712228264803430,[0, 7, 8, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨30891593309893308,[0, 9, 7, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩]
def t17340 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done .done) .done)
def c17386 : Cut := ⟨17386,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f17386 : AnnotatedLeaf := [⟨⟨24889616470825499,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17377791499607884,[2, 10, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24683421864046117,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5106764203448435,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t17386 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done .done))
def c17479 : Cut := ⟨17479,[(61310060517579817,63668139768255964),(311266461089251372,339563412097365133),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f17479 : AnnotatedLeaf := [⟨⟨9889396775667641,[0, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4925653853959972,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14354268328546513,[2, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨42888275079753808,[0, 9, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t17479 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done .done))
def c17543 : Cut := ⟨17543,[(66026219018932111,70742377520284405),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f17543 : AnnotatedLeaf := [⟨⟨48205644319139904,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨4465340359585682,[0, 9, 2, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4396690080939431,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14989919278262917,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t17543 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done .done) .done)
def c17652 : Cut := ⟨17652,[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,14148475504056880),(-18357953355256130,-17678029156913310),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f17652 : AnnotatedLeaf := [⟨⟨4541987018099496,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨50872709648180243,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10041362432482510,[4, 0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 2 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6601534939165685,[4, 0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal (.cut 3 6 true (.side 4 true) .terminal .terminal))⟩]
def t17652 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done .done) .done)
def c17653 : Cut := ⟨17653,[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,14148475504056880),(-17678029156913310,-16998104958570491),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f17653 : AnnotatedLeaf := [⟨⟨29503191334965403,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨8471600994922190,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal)))⟩,⟨⟨11320148511821112,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22762653196219229,[4, 0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17653 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done .done) .done)
def c17725 : Cut := ⟨17725,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-6458161865649292,-5381801554707744),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f17725 : AnnotatedLeaf := [⟨⟨4372716087057448,[6, 2, 7, 1, 11, 4, 12, 0, 9]⟩,.terminal⟩,⟨⟨28620705295432225,[6, 2, 7, 1, 4, 12, 0, 9]⟩,.terminal⟩,⟨⟨16163910999827207,[6, 2, 1, 3, 5, 12, 0, 9]⟩,.terminal⟩,⟨⟨22900261655611054,[6, 2, 1, 8, 4, 12, 0, 9]⟩,.terminal⟩]
def t17725 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) .done .done))
def cuts : List Cut := [c17301,c17340,c17386,c17479,c17543,c17652,c17653,c17725]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17301,t17301,c17301.box),(f17340,t17340,c17340.box),(f17386,t17386,c17386.box),(f17479,t17479,c17479.box),(f17543,t17543,c17543.box),(f17652,t17652,c17652.box),(f17653,t17653,c17653.box),(f17725,t17725,c17725.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17301 : FifthStrict.CornerKernel.rawCheck f17301 t17301 c17301.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17301 : StrictCut c17301 := physical c17301 f17301 t17301 check17301
theorem check17340 : FifthStrict.CornerKernel.rawCheck f17340 t17340 c17340.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17340 : StrictCut c17340 := physical c17340 f17340 t17340 check17340
theorem check17386 : FifthStrict.CornerKernel.rawCheck f17386 t17386 c17386.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17386 : StrictCut c17386 := physical c17386 f17386 t17386 check17386
theorem check17479 : FifthStrict.CornerKernel.rawCheck f17479 t17479 c17479.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17479 : StrictCut c17479 := physical c17479 f17479 t17479 check17479
theorem check17543 : FifthStrict.CornerKernel.rawCheck f17543 t17543 c17543.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17543 : StrictCut c17543 := physical c17543 f17543 t17543 check17543
theorem check17652 : FifthStrict.CornerKernel.rawCheck f17652 t17652 c17652.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17652 : StrictCut c17652 := physical c17652 f17652 t17652 check17652
theorem check17653 : FifthStrict.CornerKernel.rawCheck f17653 t17653 c17653.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17653 : StrictCut c17653 := physical c17653 f17653 t17653 check17653
theorem check17725 : FifthStrict.CornerKernel.rawCheck f17725 t17725 c17725.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17725 : StrictCut c17725 := physical c17725 f17725 t17725 check17725
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17301
  · exact area17340
  · exact area17386
  · exact area17479
  · exact area17543
  · exact area17652
  · exact area17653
  · exact area17725
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0333
