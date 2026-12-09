import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0123
def c14550 : Cut := ⟨14550,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(7479166181771014,8159090380113834),(-9687242798473938,-9149062643003164),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f14550 : AnnotatedLeaf := [⟨⟨27275579085482496,[6, 12, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨23121683740113664,[12, 0, 9, 7, 2, 8, 10, 1, 11, 6]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8962346005467136,[9, 2, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5844410669535232,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4498636983352064,[6, 12, 0, 9, 7, 2, 8, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2354937553977344,[6, 12, 0, 9, 7, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t14550 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)
def c14557 : Cut := ⟨14557,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(7479166181771014,8159090380113834),(-9149062643003164,-8610882487532389),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def f14557 : AnnotatedLeaf := [⟨⟨27275579085482496,[6, 12, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨23121683740113664,[12, 0, 9, 7, 2, 8, 10, 1, 11, 6]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8962346005467136,[9, 2, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5844410669535232,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4498636983352064,[6, 12, 0, 9, 7, 2, 8, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2354937553977344,[6, 12, 0, 9, 7, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t14557 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)
def c14572 : Cut := ⟨14572,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-9149062643003164,-8610882487532389),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def f14572 : AnnotatedLeaf := [⟨⟨27275579085482496,[6, 12, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨23121683740113664,[12, 0, 9, 7, 2, 8, 10, 1, 11, 6]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8962346005467136,[9, 2, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5844410669535232,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4498636983352064,[6, 12, 0, 9, 7, 2, 8, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2354937553977344,[6, 12, 0, 9, 7, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t14572 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)
def c14864 : Cut := ⟨14864,[(62489100142917890,63668139768255964),(313035020527258482,313919300246262037),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-7265432098855454,-6996342021120067),(8159090380113834,8499052479285243),(-11839963420357035,-11570873342621648),(2379734694199868,2719696793371278),(-2421810699618486,-2152720621883098)]⟩
def f14864 : AnnotatedLeaf := [⟨⟨12343372482124800,[9, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24388198725898752,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9312560544242432,[9, 2, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10684834374925056,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨7359812416037632,[12, 0, 9, 6, 7, 10, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7968815494699264,[12, 0, 9, 6, 2, 10, 3, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩]
def t14864 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done (.branch (0,3) .done .done)))
def c14879 : Cut := ⟨14879,[(62489100142917890,63668139768255964),(313035020527258482,314803579965265592),(6189958033024885,7074237752028440),(16658142859399078,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,8839014578456653),(-11839963420357035,-11301783264886261),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f14879 : AnnotatedLeaf := [⟨⟨12343372482124800,[9, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24388198725898752,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9312560544242432,[9, 2, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10684834374925056,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨7359812416037632,[12, 0, 9, 6, 7, 10, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7968815494699264,[12, 0, 9, 6, 2, 10, 3, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩]
def t14879 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done (.branch (1,3) .done .done)))
def c14895 : Cut := ⟨14895,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f14895 : AnnotatedLeaf := [⟨⟨12343372482124800,[9, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24388198725898752,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9312560544242432,[9, 2, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10684834374925056,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨7359812416037632,[12, 0, 9, 6, 7, 10, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7968815494699264,[12, 0, 9, 6, 2, 10, 3, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩]
def t14895 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done (.branch (0,3) .done .done)))
def c412 : Cut := ⟨412,[(70742377520284405,75458536021636699),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10494513031680099,-10225422953944712),(2719696793371278,4079545190056917),(-1883630544147711,-1614540466412324)]⟩
def f412 : AnnotatedLeaf := [⟨⟨8390281450041344,[12, 0, 9, 8, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23886170344589056,[12, 0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13633105301193728,[1, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩,⟨⟨865037028385280,[1, 4, 12, 0, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨18466625696992256,[3, 7, 12, 0, 9, 8, 2, 5, 10, 1]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨347960474454016,[12, 0, 8, 5, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6468413742272256,[2, 5, 1, 7, 4, 12, 0]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t412 : CornerProof.Search := (.branch (0,0) .done (.branch (0,3) .done (.branch (1,1) .done .done)))
def c688 : Cut := ⟨688,[(15327515129394953,16506554754733027),(158286069701636350,159170349420639905),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(8341792409797000,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f688 : AnnotatedLeaf := [⟨⟨27212486705062144,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16762562623417600,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨15810089933218560,[4, 0, 8, 2, 3, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6098452081257728,[0, 8, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2827067233628928,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2376395268049664,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨970540193293312,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t688 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (0,1) .done .done)))
def cuts : List Cut := [c14550,c14557,c14572,c14864,c14879,c14895,c412,c688]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f14550,t14550,c14550.box),(f14557,t14557,c14557.box),(f14572,t14572,c14572.box),(f14864,t14864,c14864.box),(f14879,t14879,c14879.box),(f14895,t14895,c14895.box),(f412,t412,c412.box),(f688,t688,c688.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check14550 : FifthStrict.CornerKernel.rawCheck f14550 t14550 c14550.box = true := check_of_batch batchCheckOK 0 rfl
theorem area14550 : StrictCut c14550 := physical c14550 f14550 t14550 check14550
theorem check14557 : FifthStrict.CornerKernel.rawCheck f14557 t14557 c14557.box = true := check_of_batch batchCheckOK 1 rfl
theorem area14557 : StrictCut c14557 := physical c14557 f14557 t14557 check14557
theorem check14572 : FifthStrict.CornerKernel.rawCheck f14572 t14572 c14572.box = true := check_of_batch batchCheckOK 2 rfl
theorem area14572 : StrictCut c14572 := physical c14572 f14572 t14572 check14572
theorem check14864 : FifthStrict.CornerKernel.rawCheck f14864 t14864 c14864.box = true := check_of_batch batchCheckOK 3 rfl
theorem area14864 : StrictCut c14864 := physical c14864 f14864 t14864 check14864
theorem check14879 : FifthStrict.CornerKernel.rawCheck f14879 t14879 c14879.box = true := check_of_batch batchCheckOK 4 rfl
theorem area14879 : StrictCut c14879 := physical c14879 f14879 t14879 check14879
theorem check14895 : FifthStrict.CornerKernel.rawCheck f14895 t14895 c14895.box = true := check_of_batch batchCheckOK 5 rfl
theorem area14895 : StrictCut c14895 := physical c14895 f14895 t14895 check14895
theorem check412 : FifthStrict.CornerKernel.rawCheck f412 t412 c412.box = true := check_of_batch batchCheckOK 6 rfl
theorem area412 : StrictCut c412 := physical c412 f412 t412 check412
theorem check688 : FifthStrict.CornerKernel.rawCheck f688 t688 c688.box = true := check_of_batch batchCheckOK 7 rfl
theorem area688 : StrictCut c688 := physical c688 f688 t688 check688
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area14550
  · exact area14557
  · exact area14572
  · exact area14864
  · exact area14879
  · exact area14895
  · exact area412
  · exact area688
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0123
