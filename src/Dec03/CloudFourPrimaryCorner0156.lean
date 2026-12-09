import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0156
def c32317 : Cut := ⟨32317,[(0,2358079250676146),(120262041784483484,122030601222490594),(5305678314021330,10611356628042660),(-13598483966856393,-12918559768513574),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f32317 : AnnotatedLeaf := [⟨⟨24586463356862976,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨14776466472753664,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨32694664208311296,[7, 9, 2, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩]
def t32317 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (1,0) .done .done) .done)) .done)
def c32927 : Cut := ⟨32927,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(538180155470774,1076360310941548)]⟩
def f32927 : AnnotatedLeaf := [⟨⟨43861409686432256,[2, 1, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨14546793638778112,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨13649390712717568,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩]
def t32927 : CornerProof.Search := (.branch (0,0) (.branch (2,1) (.branch (1,1) (.branch (1,0) .done .done) .done) .done) .done)
def c34514 : Cut := ⟨34514,[(14148475504056880,16506554754733027),(254672559073023850,268821034577080730),(0,14148475504056880),(-5022966265613908,0),(6458161865649291,8610882487532388),(-5439393586742557,-153321986866081),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,8610882487532388)]⟩
def f34514 : AnnotatedLeaf := [⟨⟨28141027529031424,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨28141027529031168,[0, 2, 1, 4, 6]⟩,.terminal⟩,⟨⟨15775538979865344,[0, 7, 1, 5]⟩,.terminal⟩]
def t34514 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (0,3) (.branch (0,0) .done .done) .done) .done))
def c34686 : Cut := ⟨34686,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-4305441243766195,-2288482893658076),(0,5439393586742556),(-4305441243766195,0)]⟩
def f34686 : AnnotatedLeaf := [⟨⟨24927520774373632,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨16457107175461120,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨30672966088093184,[1, 3, 4, 0, 6, 2]⟩,.terminal⟩]
def t34686 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,1) .done .done))) .done)
def c419 : Cut := ⟨419,[(73689976583629588,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(14278408165199210,14618370264370620),(-13992684042240132,-13454503886769358),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]⟩
def f419 : AnnotatedLeaf := [⟨⟨56495400576746240,[3, 7, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7240230745547008,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6675991587309824,[0, 5, 11, 3, 7]⟩,.terminal⟩,⟨⟨1645971128324864,[0, 5, 11, 7, 12]⟩,.terminal⟩]
def t419 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) (.branch (1,1) (.branch (2,0) .done .done) .done) .done))
def c682 : Cut := ⟨682,[(11790396253380733,12969435878718806),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,10701237261775659),(0,2719696793371278),(7332886293498267,8610882487532388),(-3059658892542689,-2719696793371279),(0,2152720621883097)]⟩
def f682 : AnnotatedLeaf := [⟨⟨44712402585754368,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2570252439010304,[4, 0, 9, 2, 5, 1]⟩,.terminal⟩,⟨⟨22875423218555136,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨1899515794608128,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t682 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done)) .done)
def c701 : Cut := ⟨701,[(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4319757646549649),(13598483966856391,14958332363542030),(-12016108208982749,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]⟩
def f701 : AnnotatedLeaf := [⟨⟨786819776941824,[8, 10, 11, 5, 6, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨40708348173162240,[0, 8, 10, 11, 6]⟩,.terminal⟩,⟨⟨25432068359868416,[0, 8, 10, 11, 1, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5130357727955456,[7, 8, 10, 11, 1, 6, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t701 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) (.branch (1,0) .done (.branch (2,3) .done .done)) .done))
def c746 : Cut := ⟨746,[(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4824724295200521),(8159090380113834,9518938776799473),(-10019532790500140,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]⟩
def f746 : AnnotatedLeaf := [⟨⟨64496780922858752,[2, 1, 11, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨4397893877352960,[0, 8, 1, 3, 4]⟩,.terminal⟩,⟨⟨3131066991810816,[4, 0, 7, 8, 1, 3]⟩,.terminal⟩,⟨⟨31852245905408,[3, 4, 12, 0, 7, 8]⟩,.terminal⟩]
def t746 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done))
def cuts : List Cut := [c32317,c32927,c34514,c34686,c419,c682,c701,c746]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32317,t32317,c32317.box),(f32927,t32927,c32927.box),(f34514,t34514,c34514.box),(f34686,t34686,c34686.box),(f419,t419,c419.box),(f682,t682,c682.box),(f701,t701,c701.box),(f746,t746,c746.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32317 : FifthStrict.CornerKernel.rawCheck f32317 t32317 c32317.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32317 : StrictCut c32317 := physical c32317 f32317 t32317 check32317
theorem check32927 : FifthStrict.CornerKernel.rawCheck f32927 t32927 c32927.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32927 : StrictCut c32927 := physical c32927 f32927 t32927 check32927
theorem check34514 : FifthStrict.CornerKernel.rawCheck f34514 t34514 c34514.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34514 : StrictCut c34514 := physical c34514 f34514 t34514 check34514
theorem check34686 : FifthStrict.CornerKernel.rawCheck f34686 t34686 c34686.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34686 : StrictCut c34686 := physical c34686 f34686 t34686 check34686
theorem check419 : FifthStrict.CornerKernel.rawCheck f419 t419 c419.box = true := check_of_batch batchCheckOK 4 rfl
theorem area419 : StrictCut c419 := physical c419 f419 t419 check419
theorem check682 : FifthStrict.CornerKernel.rawCheck f682 t682 c682.box = true := check_of_batch batchCheckOK 5 rfl
theorem area682 : StrictCut c682 := physical c682 f682 t682 check682
theorem check701 : FifthStrict.CornerKernel.rawCheck f701 t701 c701.box = true := check_of_batch batchCheckOK 6 rfl
theorem area701 : StrictCut c701 := physical c701 f701 t701 check701
theorem check746 : FifthStrict.CornerKernel.rawCheck f746 t746 c746.box = true := check_of_batch batchCheckOK 7 rfl
theorem area746 : StrictCut c746 := physical c746 f746 t746 check746
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32317
  · exact area32927
  · exact area34514
  · exact area34686
  · exact area419
  · exact area682
  · exact area701
  · exact area746
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0156
