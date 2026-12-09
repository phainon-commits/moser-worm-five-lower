import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0232
def c8248 : Cut := ⟨8248,[(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f8248 : AnnotatedLeaf := [⟨⟨39932015799229398,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨32125578238698537,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t8248 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done .done) .done)
def c8433 : Cut := ⟨8433,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8433 : AnnotatedLeaf := [⟨⟨44527883734613579,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨27529710303314356,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t8433 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done .done))
def c8439 : Cut := ⟨8439,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f8439 : AnnotatedLeaf := [⟨⟨44527883734613579,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨27529710303314356,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t8439 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done .done))
def c8588 : Cut := ⟨8588,[(70742377520284405,71921417145622478),(343542670832881130,343763740762632019),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-8879972565267777,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f8588 : AnnotatedLeaf := [⟨⟨17753405615646232,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨54304188422281703,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t8588 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done .done))
def c8589 : Cut := ⟨8589,[(70742377520284405,71921417145622478),(343763740762632019,343984810692382908),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-8879972565267777,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f8589 : AnnotatedLeaf := [⟨⟨17753405615646232,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨54304188422281703,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t8589 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c8676 : Cut := ⟨8676,[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f8676 : AnnotatedLeaf := [⟨⟨15419455028668570,[5, 0, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨56638139009259365,[5, 12, 0, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t8676 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done .done) .done)
def c8787 : Cut := ⟨8787,[(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8787 : AnnotatedLeaf := [⟨⟨41833704120558200,[7, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨30223889917369735,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.rotate 8 .terminal)⟩]
def t8787 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done .done) .done)
def c9168 : Cut := ⟨9168,[(0,589519812669036),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9499862789785829),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(954984337816241,2152720621883097)]⟩
def f9168 : AnnotatedLeaf := [⟨⟨2147374308693453,[4, 7, 0, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨69910219729234482,[4, 7, 12, 9, 2, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t9168 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def cuts : List Cut := [c8248,c8433,c8439,c8588,c8589,c8676,c8787,c9168]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8248,t8248,c8248.box),(f8433,t8433,c8433.box),(f8439,t8439,c8439.box),(f8588,t8588,c8588.box),(f8589,t8589,c8589.box),(f8676,t8676,c8676.box),(f8787,t8787,c8787.box),(f9168,t9168,c9168.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8248 : FifthStrict.CornerKernel.rawCheck f8248 t8248 c8248.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8248 : StrictCut c8248 := physical c8248 f8248 t8248 check8248
theorem check8433 : FifthStrict.CornerKernel.rawCheck f8433 t8433 c8433.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8433 : StrictCut c8433 := physical c8433 f8433 t8433 check8433
theorem check8439 : FifthStrict.CornerKernel.rawCheck f8439 t8439 c8439.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8439 : StrictCut c8439 := physical c8439 f8439 t8439 check8439
theorem check8588 : FifthStrict.CornerKernel.rawCheck f8588 t8588 c8588.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8588 : StrictCut c8588 := physical c8588 f8588 t8588 check8588
theorem check8589 : FifthStrict.CornerKernel.rawCheck f8589 t8589 c8589.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8589 : StrictCut c8589 := physical c8589 f8589 t8589 check8589
theorem check8676 : FifthStrict.CornerKernel.rawCheck f8676 t8676 c8676.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8676 : StrictCut c8676 := physical c8676 f8676 t8676 check8676
theorem check8787 : FifthStrict.CornerKernel.rawCheck f8787 t8787 c8787.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8787 : StrictCut c8787 := physical c8787 f8787 t8787 check8787
theorem check9168 : FifthStrict.CornerKernel.rawCheck f9168 t9168 c9168.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9168 : StrictCut c9168 := physical c9168 f9168 t9168 check9168
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8248
  · exact area8433
  · exact area8439
  · exact area8588
  · exact area8589
  · exact area8676
  · exact area8787
  · exact area9168
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0232
