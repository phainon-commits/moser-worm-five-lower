import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0200
def c16098 : Cut := ⟨16098,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16098 : AnnotatedLeaf := [⟨⟨5281975768891789,[0, 6, 2, 7, 1, 11, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2400334723948679,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3630754602058462,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10603096969820725,[6, 2, 7, 10, 1, 8, 4, 0]⟩,(.rotate 7 .terminal)⟩,⟨⟨35569810645786857,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨14571621327421422,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t16098 : CornerProof.Search := (.branch (1,0) .done .done)
def c16151 : Cut := ⟨16151,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-12918559768513574,-12238635570170754),(-7534522176590841,-6458161865649292),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f16151 : AnnotatedLeaf := [⟨⟨2831926640200539,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11341423228230434,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨33534171616166999,[0, 6, 2, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4582488137208031,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4305019130380319,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨15462565285741611,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t16151 : CornerProof.Search := (.branch (1,0) .done .done)
def c16172 : Cut := ⟨16172,[(70152857707615368,70742377520284405),(343984810692382908,344869090411386463),(1768559438007110,3537118876014220),(-13598483966856393,-12918559768513574),(-7534522176590841,-6458161865649292),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f16172 : AnnotatedLeaf := [⟨⟨11111964250755155,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4829063603513485,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨12046256313694683,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7761192381061662,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28021639139130381,[6, 2, 7, 10, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨8287478349772566,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t16172 : CornerProof.Search := (.branch (2,1) .done .done)
def c16190 : Cut := ⟨16190,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,14148475504056880),(-8839014578456656,-8159090380113836),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f16190 : AnnotatedLeaf := [⟨⟨5608143963575143,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18712108034545129,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2188830265333741,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22357298078517962,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14061963153447587,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9129250542508371,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)))⟩]
def t16190 : CornerProof.Search := (.branch (1,3) .done .done)
def c16288 : Cut := ⟨16288,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,7074237752028440),(0,1359848396685639),(-8610882487532389,-5381801554707744),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,0)]⟩
def f16288 : AnnotatedLeaf := [⟨⟨12751764434699879,[0, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1120715867354753,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17801713963437982,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨2414790848807309,[6, 2, 7, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨26401710349951090,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11566898573676920,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t16288 : CornerProof.Search := (.branch (2,0) .done .done)
def c16664 : Cut := ⟨16664,[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-12726875669661586,-10763603109415486),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f16664 : AnnotatedLeaf := [⟨⟨1800258538751540,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6855200289662184,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5468111708500808,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10576916799185180,[0, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44770365248713769,[0, 9, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2586741453114452,[0, 6, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t16664 : CornerProof.Search := (.branch (2,0) .done .done)
def c16718 : Cut := ⟨16718,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,14148475504056880),(-19717801751941769,-19037877553598949),(-7534522176590841,-6996342021120067),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-6458161865649292,0)]⟩
def f16718 : AnnotatedLeaf := [⟨⟨4735816969545546,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.rotate 7 .terminal)⟩,⟨⟨7006441469385233,[4, 0, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19305925894697328,[4, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13007125306985626,[4, 0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20498865520901861,[4, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨7503418876412338,[4, 6, 2, 1, 11, 3, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t16718 : CornerProof.Search := (.branch (1,3) .done .done)
def c16759 : Cut := ⟨16759,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f16759 : AnnotatedLeaf := [⟨⟨13914007395643074,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5750678867914976,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8628185830332089,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16541013554069016,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13637395081274267,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13586313308694510,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t16759 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c16098,c16151,c16172,c16190,c16288,c16664,c16718,c16759]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16098,t16098,c16098.box),(f16151,t16151,c16151.box),(f16172,t16172,c16172.box),(f16190,t16190,c16190.box),(f16288,t16288,c16288.box),(f16664,t16664,c16664.box),(f16718,t16718,c16718.box),(f16759,t16759,c16759.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16098 : FifthStrict.CornerKernel.rawCheck f16098 t16098 c16098.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16098 : StrictCut c16098 := physical c16098 f16098 t16098 check16098
theorem check16151 : FifthStrict.CornerKernel.rawCheck f16151 t16151 c16151.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16151 : StrictCut c16151 := physical c16151 f16151 t16151 check16151
theorem check16172 : FifthStrict.CornerKernel.rawCheck f16172 t16172 c16172.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16172 : StrictCut c16172 := physical c16172 f16172 t16172 check16172
theorem check16190 : FifthStrict.CornerKernel.rawCheck f16190 t16190 c16190.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16190 : StrictCut c16190 := physical c16190 f16190 t16190 check16190
theorem check16288 : FifthStrict.CornerKernel.rawCheck f16288 t16288 c16288.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16288 : StrictCut c16288 := physical c16288 f16288 t16288 check16288
theorem check16664 : FifthStrict.CornerKernel.rawCheck f16664 t16664 c16664.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16664 : StrictCut c16664 := physical c16664 f16664 t16664 check16664
theorem check16718 : FifthStrict.CornerKernel.rawCheck f16718 t16718 c16718.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16718 : StrictCut c16718 := physical c16718 f16718 t16718 check16718
theorem check16759 : FifthStrict.CornerKernel.rawCheck f16759 t16759 c16759.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16759 : StrictCut c16759 := physical c16759 f16759 t16759 check16759
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16098
  · exact area16151
  · exact area16172
  · exact area16190
  · exact area16288
  · exact area16664
  · exact area16718
  · exact area16759
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0200
