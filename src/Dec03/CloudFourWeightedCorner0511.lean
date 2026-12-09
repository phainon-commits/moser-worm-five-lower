import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0511
def c2683 : Cut := ⟨2683,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-5180160627583587),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]⟩
def f2683 : AnnotatedLeaf := [⟨⟨8620653857571901,[4, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22722580022619698,[4, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33344509975821273,[4, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7369850181915061,[4, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2683 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done)
def c2694 : Cut := ⟨2694,[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,28296951008113761),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]⟩
def f2694 : AnnotatedLeaf := [⟨⟨4441554652196920,[2, 1, 4, 0, 6]⟩,.terminal⟩,⟨⟨18504293015303130,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨24459265532858495,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨24652480837569389,[2, 7, 1, 4, 0, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩]
def t2694 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done))
def c2781 : Cut := ⟨2781,[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(0,14148475504056880),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f2781 : AnnotatedLeaf := [⟨⟨514700116395921,[0, 6, 2, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3847480573952429,[0, 6, 2, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨58189882723619515,[0, 6, 2, 7, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨9505530623960069,[0, 6, 2, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t2781 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def c2798 : Cut := ⟨2798,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f2798 : AnnotatedLeaf := [⟨⟨1602513549564234,[4, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33393432902832572,[4, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4266928333250366,[4, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32794719252280762,[0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t2798 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done)
def c2853 : Cut := ⟨2853,[(66026219018932111,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,14148475504056880),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f2853 : AnnotatedLeaf := [⟨⟨11408221782233320,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18474990020529063,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21679538011919321,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20494844223246231,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t2853 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (2,3) .done .done)) .done)
def c2862 : Cut := ⟨2862,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-5439393586742557,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f2862 : AnnotatedLeaf := [⟨⟨10991338325126189,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6699444413442283,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5165926802802899,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨49200884496556563,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t2862 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c2890 : Cut := ⟨2890,[(56593902016227524,66026219018932111),(339563412097365133,343100530973379353),(0,14148475504056880),(10878787173485113,16318180760227669),(-9687242798473938,-8610882487532389),(2719696793371278,10878787173485113),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]⟩
def f2890 : AnnotatedLeaf := [⟨⟨5335925583060337,[0, 6, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨17984857922345383,[0, 6, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨6591067702339013,[2, 1, 8, 5, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨42145742830183202,[0, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t2890 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done))
def c2916 : Cut := ⟨2916,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f2916 : AnnotatedLeaf := [⟨⟨5436865662228518,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3156223499492896,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4936576416121835,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨58527928460084685,[0, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t2916 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def cuts : List Cut := [c2683,c2694,c2781,c2798,c2853,c2862,c2890,c2916]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2683,t2683,c2683.box),(f2694,t2694,c2694.box),(f2781,t2781,c2781.box),(f2798,t2798,c2798.box),(f2853,t2853,c2853.box),(f2862,t2862,c2862.box),(f2890,t2890,c2890.box),(f2916,t2916,c2916.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2683 : FifthStrict.CornerKernel.rawCheck f2683 t2683 c2683.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2683 : StrictCut c2683 := physical c2683 f2683 t2683 check2683
theorem check2694 : FifthStrict.CornerKernel.rawCheck f2694 t2694 c2694.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2694 : StrictCut c2694 := physical c2694 f2694 t2694 check2694
theorem check2781 : FifthStrict.CornerKernel.rawCheck f2781 t2781 c2781.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2781 : StrictCut c2781 := physical c2781 f2781 t2781 check2781
theorem check2798 : FifthStrict.CornerKernel.rawCheck f2798 t2798 c2798.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2798 : StrictCut c2798 := physical c2798 f2798 t2798 check2798
theorem check2853 : FifthStrict.CornerKernel.rawCheck f2853 t2853 c2853.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2853 : StrictCut c2853 := physical c2853 f2853 t2853 check2853
theorem check2862 : FifthStrict.CornerKernel.rawCheck f2862 t2862 c2862.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2862 : StrictCut c2862 := physical c2862 f2862 t2862 check2862
theorem check2890 : FifthStrict.CornerKernel.rawCheck f2890 t2890 c2890.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2890 : StrictCut c2890 := physical c2890 f2890 t2890 check2890
theorem check2916 : FifthStrict.CornerKernel.rawCheck f2916 t2916 c2916.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2916 : StrictCut c2916 := physical c2916 f2916 t2916 check2916
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2683
  · exact area2694
  · exact area2781
  · exact area2798
  · exact area2853
  · exact area2862
  · exact area2890
  · exact area2916
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0511
