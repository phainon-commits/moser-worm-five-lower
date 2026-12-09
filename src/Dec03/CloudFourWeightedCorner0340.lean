import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0340
def c20683 : Cut := ⟨20683,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f20683 : AnnotatedLeaf := [⟨⟨20859853098272015,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨10645363875416243,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22136471262877755,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18415905801361921,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20683 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done .done) .done)
def c20692 : Cut := ⟨20692,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-3229080932824647,0)]⟩
def f20692 : AnnotatedLeaf := [⟨⟨28933851501343738,[4, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24739141166530338,[4, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2443262387035501,[4, 0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15941338983018358,[4, 0, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t20692 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) .done)
def c20708 : Cut := ⟨20708,[(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(-6459279884256787,-6119317785085377),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f20708 : AnnotatedLeaf := [⟨⟨2305338606055,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25083533400329540,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19263566838042133,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27708188460950207,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t20708 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done .done) .done)
def c20727 : Cut := ⟨20727,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f20727 : AnnotatedLeaf := [⟨⟨16408298941692858,[0, 6, 2, 1, 11, 8, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨2701967526761404,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16228211810039734,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨36719115759433939,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20727 : CornerProof.Search := (.branch (1,3) (.branch (1,1) .done .done) .done)
def c20729 : Cut := ⟨20729,[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(0,7074237752028440),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f20729 : AnnotatedLeaf := [⟨⟨2305338606055,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25083533400329540,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19263566838042133,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27708188460950207,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t20729 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done .done) .done)
def c20730 : Cut := ⟨20730,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f20730 : AnnotatedLeaf := [⟨⟨13157197784590973,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5165027091683742,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨45483143908899798,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8252225252753421,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t20730 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done .done))
def c20736 : Cut := ⟨20736,[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-8499052479285246,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f20736 : AnnotatedLeaf := [⟨⟨15419416766086136,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15371170315767665,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18910821424450819,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22356185531623314,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t20736 : CornerProof.Search := (.branch (0,0) (.branch (0,3) .done .done) .done)
def c20737 : Cut := ⟨20737,[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-9518938776799475,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-8872451553890)]⟩
def f20737 : AnnotatedLeaf := [⟨⟨1280381371173988,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29318896875192695,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨5110464571964600,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36347851219596650,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t20737 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def cuts : List Cut := [c20683,c20692,c20708,c20727,c20729,c20730,c20736,c20737]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20683,t20683,c20683.box),(f20692,t20692,c20692.box),(f20708,t20708,c20708.box),(f20727,t20727,c20727.box),(f20729,t20729,c20729.box),(f20730,t20730,c20730.box),(f20736,t20736,c20736.box),(f20737,t20737,c20737.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20683 : FifthStrict.CornerKernel.rawCheck f20683 t20683 c20683.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20683 : StrictCut c20683 := physical c20683 f20683 t20683 check20683
theorem check20692 : FifthStrict.CornerKernel.rawCheck f20692 t20692 c20692.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20692 : StrictCut c20692 := physical c20692 f20692 t20692 check20692
theorem check20708 : FifthStrict.CornerKernel.rawCheck f20708 t20708 c20708.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20708 : StrictCut c20708 := physical c20708 f20708 t20708 check20708
theorem check20727 : FifthStrict.CornerKernel.rawCheck f20727 t20727 c20727.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20727 : StrictCut c20727 := physical c20727 f20727 t20727 check20727
theorem check20729 : FifthStrict.CornerKernel.rawCheck f20729 t20729 c20729.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20729 : StrictCut c20729 := physical c20729 f20729 t20729 check20729
theorem check20730 : FifthStrict.CornerKernel.rawCheck f20730 t20730 c20730.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20730 : StrictCut c20730 := physical c20730 f20730 t20730 check20730
theorem check20736 : FifthStrict.CornerKernel.rawCheck f20736 t20736 c20736.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20736 : StrictCut c20736 := physical c20736 f20736 t20736 check20736
theorem check20737 : FifthStrict.CornerKernel.rawCheck f20737 t20737 c20737.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20737 : StrictCut c20737 := physical c20737 f20737 t20737 check20737
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20683
  · exact area20692
  · exact area20708
  · exact area20727
  · exact area20729
  · exact area20730
  · exact area20736
  · exact area20737
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0340
