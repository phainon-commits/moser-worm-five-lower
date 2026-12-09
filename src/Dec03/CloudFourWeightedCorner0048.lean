import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0048
def c12097 : Cut := ⟨12097,[(66026219018932111,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-1076360310941549,0)]⟩
def f12097 : AnnotatedLeaf := [⟨⟨17546294508328282,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30814482532958283,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨23696816996641370,[0, 6, 7, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t12097 : CornerProof.Search := (.branch (2,1) .done .done)
def c12099 : Cut := ⟨12099,[(66026219018932111,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f12099 : AnnotatedLeaf := [⟨⟨64607325563453913,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨312525170442351,[0, 9, 2, 1, 3, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7137743304031670,[2, 10, 1, 3, 5, 0, 9]⟩,(.rotate 4 .terminal)⟩]
def t12099 : CornerProof.Search := (.branch (0,1) .done .done)
def c12179 : Cut := ⟨12179,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10745185188379392,-9687242798473938),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-197414028657890)]⟩
def f12179 : AnnotatedLeaf := [⟨⟨13564693350765839,[0, 6, 2, 1, 11, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨4241431474175986,[4, 6, 2, 1, 11, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨54251469212986110,[4, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t12179 : CornerProof.Search := (.branch (2,0) .done .done)
def c12437 : Cut := ⟨12437,[(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2039772595028460,-1359848396685640),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f12437 : AnnotatedLeaf := [⟨⟨18283326547971706,[2, 7, 10, 1, 11, 3, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨32350298452909805,[2, 7, 10, 1, 5, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21423969037046424,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t12437 : CornerProof.Search := (.branch (2,1) .done .done)
def c12889 : Cut := ⟨12889,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8341792409797002),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f12889 : AnnotatedLeaf := [⟨⟨19741553898506106,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨35469264541055092,[6, 2, 7, 1, 11, 8, 5, 4, 0, 9]⟩,(.rotate 2 .terminal)⟩,⟨⟨16846775598366736,[6, 2, 7, 10, 1, 3, 4, 0, 9]⟩,(.rotate 5 .terminal)⟩]
def t12889 : CornerProof.Search := (.branch (2,0) .done .done)
def c13160 : Cut := ⟨13160,[(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-5439393586742557,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f13160 : AnnotatedLeaf := [⟨⟨4182432877905552,[4, 7, 12, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨32154112397419211,[0, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨35721048762603172,[0, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t13160 : CornerProof.Search := (.branch (2,3) .done .done)
def c13189 : Cut := ⟨13189,[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(6458161865649291,7534522176590839),(-11558711371827934,-10878787173485114),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]⟩
def f13189 : AnnotatedLeaf := [⟨⟨7773105230738389,[7, 0, 9, 8, 5, 1, 11, 4]⟩,.terminal⟩,⟨⟨6120079523926349,[9, 8, 5, 10, 1, 4, 7, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨58164409283263196,[7, 0, 9, 2, 5, 1, 6, 4]⟩,.terminal⟩]
def t13189 : CornerProof.Search := (.branch (1,3) .done .done)
def c13264 : Cut := ⟨13264,[(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(2715496195926837,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]⟩
def f13264 : AnnotatedLeaf := [⟨⟨42661342801813469,[8, 1, 11, 4, 7, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2319195497561704,[0, 2, 1, 6, 7]⟩,.terminal⟩,⟨⟨27077055738552762,[0, 2, 10, 1, 6, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t13264 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c12097,c12099,c12179,c12437,c12889,c13160,c13189,c13264]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12097,t12097,c12097.box),(f12099,t12099,c12099.box),(f12179,t12179,c12179.box),(f12437,t12437,c12437.box),(f12889,t12889,c12889.box),(f13160,t13160,c13160.box),(f13189,t13189,c13189.box),(f13264,t13264,c13264.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12097 : FifthStrict.CornerKernel.rawCheck f12097 t12097 c12097.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12097 : StrictCut c12097 := physical c12097 f12097 t12097 check12097
theorem check12099 : FifthStrict.CornerKernel.rawCheck f12099 t12099 c12099.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12099 : StrictCut c12099 := physical c12099 f12099 t12099 check12099
theorem check12179 : FifthStrict.CornerKernel.rawCheck f12179 t12179 c12179.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12179 : StrictCut c12179 := physical c12179 f12179 t12179 check12179
theorem check12437 : FifthStrict.CornerKernel.rawCheck f12437 t12437 c12437.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12437 : StrictCut c12437 := physical c12437 f12437 t12437 check12437
theorem check12889 : FifthStrict.CornerKernel.rawCheck f12889 t12889 c12889.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12889 : StrictCut c12889 := physical c12889 f12889 t12889 check12889
theorem check13160 : FifthStrict.CornerKernel.rawCheck f13160 t13160 c13160.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13160 : StrictCut c13160 := physical c13160 f13160 t13160 check13160
theorem check13189 : FifthStrict.CornerKernel.rawCheck f13189 t13189 c13189.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13189 : StrictCut c13189 := physical c13189 f13189 t13189 check13189
theorem check13264 : FifthStrict.CornerKernel.rawCheck f13264 t13264 c13264.box = true := check_of_batch batchCheckOK 7 rfl
theorem area13264 : StrictCut c13264 := physical c13264 f13264 t13264 check13264
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12097
  · exact area12099
  · exact area12179
  · exact area12437
  · exact area12889
  · exact area13160
  · exact area13189
  · exact area13264
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0048
