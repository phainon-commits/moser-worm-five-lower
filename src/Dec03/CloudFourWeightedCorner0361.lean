import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0361
def c32509 : Cut := ⟨32509,[(4716158501352293,9432317002704587),(113187804032455044,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(3968696651276566,8610882487532388),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f32509 : AnnotatedLeaf := [⟨⟨33815392700158467,[0, 9, 8, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨30166608423398616,[4, 0, 9, 2, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨2542200201739211,[9, 2, 10, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5533392712631640,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t32509 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c32510 : Cut := ⟨32510,[(4716158501352293,9432317002704587),(113187804032455044,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(3968695930700626,8610882487532388),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f32510 : AnnotatedLeaf := [⟨⟨4325347586464735,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28986786984412890,[0, 9, 8, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨30270667833921713,[0, 9, 2, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨8474791633128596,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t32510 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c32531 : Cut := ⟨32531,[(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(3537118876014220,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]⟩
def f32531 : AnnotatedLeaf := [⟨⟨20376720116787417,[0, 8, 5, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨19508424667478505,[0, 9, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨9525739752668758,[0, 9, 8, 5, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22646709500993253,[0, 9, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t32531 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) .done .done))
def c32548 : Cut := ⟨32548,[(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-2719696793371279,0),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f32548 : AnnotatedLeaf := [⟨⟨41218357992035367,[8, 1, 11, 4, 7, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6635279720024894,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17082899398887365,[0, 9, 2, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7121056926980307,[0, 9, 2, 1, 6, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t32548 : CornerProof.Search := (.branch (2,3) (.branch (0,0) .done .done) .done)
def c32606 : Cut := ⟨32606,[(16506554754733027,18864634005409174),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f32606 : AnnotatedLeaf := [⟨⟨6555996760361598,[4, 0, 8, 1, 3, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨1946606645604837,[8, 1, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨55046991697474088,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8507998934487412,[8, 1, 3, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t32606 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done .done) .done)
def c32625 : Cut := ⟨32625,[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1883630544147711)]⟩
def f32625 : AnnotatedLeaf := [⟨⟨17234343132507255,[0, 2, 10, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35764885071993740,[0, 9, 7, 8, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15557421686360357,[0, 9, 8, 10, 11, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3500944147066582,[0, 9, 7, 8, 10, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t32625 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c32631 : Cut := ⟨32631,[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f32631 : AnnotatedLeaf := [⟨⟨12510620813948192,[0, 7, 8, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3837015001051955,[0, 9, 7, 8, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨33472932677240331,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22237025545687456,[0, 9, 2, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t32631 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c32939 : Cut := ⟨32939,[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f32939 : AnnotatedLeaf := [⟨⟨6506977066557503,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10277283669064936,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨31366280636953503,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23907052665351992,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t32939 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def cuts : List Cut := [c32509,c32510,c32531,c32548,c32606,c32625,c32631,c32939]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32509,t32509,c32509.box),(f32510,t32510,c32510.box),(f32531,t32531,c32531.box),(f32548,t32548,c32548.box),(f32606,t32606,c32606.box),(f32625,t32625,c32625.box),(f32631,t32631,c32631.box),(f32939,t32939,c32939.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32509 : FifthStrict.CornerKernel.rawCheck f32509 t32509 c32509.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32509 : StrictCut c32509 := physical c32509 f32509 t32509 check32509
theorem check32510 : FifthStrict.CornerKernel.rawCheck f32510 t32510 c32510.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32510 : StrictCut c32510 := physical c32510 f32510 t32510 check32510
theorem check32531 : FifthStrict.CornerKernel.rawCheck f32531 t32531 c32531.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32531 : StrictCut c32531 := physical c32531 f32531 t32531 check32531
theorem check32548 : FifthStrict.CornerKernel.rawCheck f32548 t32548 c32548.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32548 : StrictCut c32548 := physical c32548 f32548 t32548 check32548
theorem check32606 : FifthStrict.CornerKernel.rawCheck f32606 t32606 c32606.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32606 : StrictCut c32606 := physical c32606 f32606 t32606 check32606
theorem check32625 : FifthStrict.CornerKernel.rawCheck f32625 t32625 c32625.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32625 : StrictCut c32625 := physical c32625 f32625 t32625 check32625
theorem check32631 : FifthStrict.CornerKernel.rawCheck f32631 t32631 c32631.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32631 : StrictCut c32631 := physical c32631 f32631 t32631 check32631
theorem check32939 : FifthStrict.CornerKernel.rawCheck f32939 t32939 c32939.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32939 : StrictCut c32939 := physical c32939 f32939 t32939 check32939
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32509
  · exact area32510
  · exact area32531
  · exact area32548
  · exact area32606
  · exact area32625
  · exact area32631
  · exact area32939
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0361
