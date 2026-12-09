import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0009
def c9505 : Cut := ⟨9505,[(0,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4272799874242954)]⟩
def f9505 : AnnotatedLeaf := [⟨⟨57873770237915579,[4, 7, 0, 9, 8, 5, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14183823800012356,[4, 7, 12, 0, 9, 8, 1, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def t9505 : CornerProof.Search := (.branch (2,1) .done .done)
def c9616 : Cut := ⟨9616,[(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10520529786295463,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]⟩
def f9616 : AnnotatedLeaf := [⟨⟨53049087303774035,[0, 8, 10, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19008506734153900,[0, 9, 8, 10, 11, 6]⟩,(.rotate 3 .terminal)⟩]
def t9616 : CornerProof.Search := (.branch (2,0) .done .done)
def c9643 : Cut := ⟨9643,[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]⟩
def f9643 : AnnotatedLeaf := [⟨⟨53049087303774035,[0, 8, 10, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19008506734153900,[0, 9, 8, 10, 11, 6]⟩,(.rotate 3 .terminal)⟩]
def t9643 : CornerProof.Search := (.branch (2,0) .done .done)
def c9704 : Cut := ⟨9704,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-12373026045499235,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9704 : AnnotatedLeaf := [⟨⟨33093915136920383,[4, 0, 9, 6, 2, 1, 11]⟩,(.cut 3 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38963678901007552,[2, 10, 1, 4, 0, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t9704 : CornerProof.Search := (.branch (0,0) .done .done)
def c9711 : Cut := ⟨9711,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16998104958570491),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-604321821038188)]⟩
def f9711 : AnnotatedLeaf := [⟨⟨60438968560082918,[2, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11618625477845017,[6, 2, 10, 1, 8, 5, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t9711 : CornerProof.Search := (.branch (2,3) .done .done)
def c9739 : Cut := ⟨9739,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f9739 : AnnotatedLeaf := [⟨⟨29019397152997913,[4, 6, 2, 10, 1, 11, 12, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨43038196884930022,[4, 6, 2, 10, 1]⟩,.terminal⟩]
def t9739 : CornerProof.Search := (.branch (2,3) .done .done)
def c10145 : Cut := ⟨10145,[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4445257475781747),(9518938776799473,10878787173485113),(-10332328321035322,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f10145 : AnnotatedLeaf := [⟨⟨9415870008217022,[8, 10, 1, 3, 4, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨62641724029710913,[8, 10, 1, 3, 6, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t10145 : CornerProof.Search := (.branch (0,1) .done .done)
def c10160 : Cut := ⟨10160,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10160 : AnnotatedLeaf := [⟨⟨44219188569409532,[0, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27838405468518403,[0, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t10160 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c9505,c9616,c9643,c9704,c9711,c9739,c10145,c10160]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9505,t9505,c9505.box),(f9616,t9616,c9616.box),(f9643,t9643,c9643.box),(f9704,t9704,c9704.box),(f9711,t9711,c9711.box),(f9739,t9739,c9739.box),(f10145,t10145,c10145.box),(f10160,t10160,c10160.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9505 : FifthStrict.CornerKernel.rawCheck f9505 t9505 c9505.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9505 : StrictCut c9505 := physical c9505 f9505 t9505 check9505
theorem check9616 : FifthStrict.CornerKernel.rawCheck f9616 t9616 c9616.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9616 : StrictCut c9616 := physical c9616 f9616 t9616 check9616
theorem check9643 : FifthStrict.CornerKernel.rawCheck f9643 t9643 c9643.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9643 : StrictCut c9643 := physical c9643 f9643 t9643 check9643
theorem check9704 : FifthStrict.CornerKernel.rawCheck f9704 t9704 c9704.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9704 : StrictCut c9704 := physical c9704 f9704 t9704 check9704
theorem check9711 : FifthStrict.CornerKernel.rawCheck f9711 t9711 c9711.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9711 : StrictCut c9711 := physical c9711 f9711 t9711 check9711
theorem check9739 : FifthStrict.CornerKernel.rawCheck f9739 t9739 c9739.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9739 : StrictCut c9739 := physical c9739 f9739 t9739 check9739
theorem check10145 : FifthStrict.CornerKernel.rawCheck f10145 t10145 c10145.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10145 : StrictCut c10145 := physical c10145 f10145 t10145 check10145
theorem check10160 : FifthStrict.CornerKernel.rawCheck f10160 t10160 c10160.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10160 : StrictCut c10160 := physical c10160 f10160 t10160 check10160
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9505
  · exact area9616
  · exact area9643
  · exact area9704
  · exact area9711
  · exact area9739
  · exact area10145
  · exact area10160
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0009
