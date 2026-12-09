import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0343
def c21768 : Cut := ⟨21768,[(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f21768 : AnnotatedLeaf := [⟨⟨20069600923222573,[0, 2, 7, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16633701508969366,[0, 6, 2, 7, 12, 1, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4978715264769651,[0, 6, 2, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30375576340966344,[0, 6, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t21768 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c21779 : Cut := ⟨21779,[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-7942033091033236,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21779 : AnnotatedLeaf := [⟨⟨12142123826472969,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17205363297567457,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15173077936919502,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27537028976968006,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t21779 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) .done)
def c21780 : Cut := ⟨21780,[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(5439393586742556,6799241983428195),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-7487918207070870,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21780 : AnnotatedLeaf := [⟨⟨12142123826472969,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17205363297567457,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15173077936919502,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27537028976968006,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t21780 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) .done)
def c25436 : Cut := ⟨25436,[(71190887830720333,71232063598742005),(343100530973379353,344604553604916212),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25436 : AnnotatedLeaf := [⟨⟨10874751948218989,[0, 6, 2, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13579089161017924,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨28711433372373350,[0, 6, 2, 7, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨18892319556317670,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t25436 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) .done .done))
def c25454 : Cut := ⟨25454,[(71190887830720333,71232063598742005),(344728080908981231,344769256677002903),(3597886077638097,3721413381703116),(-13935491528299065,-13647261152147355),(-7534522176590841,-7334798065236749),(-14073110761309414,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25454 : AnnotatedLeaf := [⟨⟨22277617079340878,[6, 2, 7, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7566651136996225,[4, 0, 6, 2, 7, 1, 3]⟩,(.rotate 1 .terminal)⟩,⟨⟨29062837044500841,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13150488777089989,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩]
def t25454 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) .done)
def c25788 : Cut := ⟨25788,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-6458161865649292,-2152720621883098)]⟩
def f25788 : AnnotatedLeaf := [⟨⟨21484918499193872,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34985202953356128,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6983780148693839,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8603692436684095,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t25788 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) .done .done))
def c25801 : Cut := ⟨25801,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-17678029156913310,-16998104958570491),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f25801 : AnnotatedLeaf := [⟨⟨1803874388820363,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨1530398309451076,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨22620495308570225,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨46102826031086270,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25801 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c25802 : Cut := ⟨25802,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f25802 : AnnotatedLeaf := [⟨⟨1803874388820363,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨1530398309451076,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨22620495308570225,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨46102826031086270,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25802 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def cuts : List Cut := [c21768,c21779,c21780,c25436,c25454,c25788,c25801,c25802]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21768,t21768,c21768.box),(f21779,t21779,c21779.box),(f21780,t21780,c21780.box),(f25436,t25436,c25436.box),(f25454,t25454,c25454.box),(f25788,t25788,c25788.box),(f25801,t25801,c25801.box),(f25802,t25802,c25802.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21768 : FifthStrict.CornerKernel.rawCheck f21768 t21768 c21768.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21768 : StrictCut c21768 := physical c21768 f21768 t21768 check21768
theorem check21779 : FifthStrict.CornerKernel.rawCheck f21779 t21779 c21779.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21779 : StrictCut c21779 := physical c21779 f21779 t21779 check21779
theorem check21780 : FifthStrict.CornerKernel.rawCheck f21780 t21780 c21780.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21780 : StrictCut c21780 := physical c21780 f21780 t21780 check21780
theorem check25436 : FifthStrict.CornerKernel.rawCheck f25436 t25436 c25436.box = true := check_of_batch batchCheckOK 3 rfl
theorem area25436 : StrictCut c25436 := physical c25436 f25436 t25436 check25436
theorem check25454 : FifthStrict.CornerKernel.rawCheck f25454 t25454 c25454.box = true := check_of_batch batchCheckOK 4 rfl
theorem area25454 : StrictCut c25454 := physical c25454 f25454 t25454 check25454
theorem check25788 : FifthStrict.CornerKernel.rawCheck f25788 t25788 c25788.box = true := check_of_batch batchCheckOK 5 rfl
theorem area25788 : StrictCut c25788 := physical c25788 f25788 t25788 check25788
theorem check25801 : FifthStrict.CornerKernel.rawCheck f25801 t25801 c25801.box = true := check_of_batch batchCheckOK 6 rfl
theorem area25801 : StrictCut c25801 := physical c25801 f25801 t25801 check25801
theorem check25802 : FifthStrict.CornerKernel.rawCheck f25802 t25802 c25802.box = true := check_of_batch batchCheckOK 7 rfl
theorem area25802 : StrictCut c25802 := physical c25802 f25802 t25802 check25802
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21768
  · exact area21779
  · exact area21780
  · exact area25436
  · exact area25454
  · exact area25788
  · exact area25801
  · exact area25802
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0343
