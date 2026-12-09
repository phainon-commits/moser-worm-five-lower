import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0376
def c9242 : Cut := ⟨9242,[(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9242 : AnnotatedLeaf := [⟨⟨1528833794969324,[0, 7, 8, 1, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨887672168691275,[0, 9, 2, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18599199640064921,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨27602976663492270,[8, 10, 11, 6, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨23438911770710144,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9242 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c9409 : Cut := ⟨9409,[(4716158501352293,7074237752028440),(431528502873734856,433297062311741966),(0,14148475504056880),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,6458161865649291)]⟩
def f9409 : AnnotatedLeaf := [⟨⟨22756297860540272,[8, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8056373216561491,[0, 6, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7117997793883021,[0, 6, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6809665726895331,[0, 2, 6, 10, 1, 11, 7, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27317259440047819,[8, 9, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t9409 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) .done)
def c9751 : Cut := ⟨9751,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f9751 : AnnotatedLeaf := [⟨⟨248815664846499,[0, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨411623673679704,[0, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2690407975468245,[0, 6, 2, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44307700370930833,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24399046353002652,[2, 7, 1, 5, 0, 6]⟩,(.rotate 3 .terminal)⟩]
def t9751 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done .done))
def c9756 : Cut := ⟨9756,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f9756 : AnnotatedLeaf := [⟨⟨17928739450179905,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨803776736128237,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨11029911680933502,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨37668457013219831,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨4626709157466458,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩]
def t9756 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c9975 : Cut := ⟨9975,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(10878787173485113,16318180760227669),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-377708614124249)]⟩
def f9975 : AnnotatedLeaf := [⟨⟨17980745289242517,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6617932063815113,[2, 7, 1, 3, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨5203759700600031,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14069270225821290,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨28185886758448983,[0, 9, 6, 2, 7, 10, 11, 8, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t9975 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c10107 : Cut := ⟨10107,[(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(3537118876014220,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f10107 : AnnotatedLeaf := [⟨⟨16550041777600203,[0, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7776399055419457,[4, 12, 0, 8, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12623906376587702,[0, 9, 2, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 9 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6292493674735938,[4, 7, 0, 8, 10, 1, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28814753153584633,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t10107 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done .done) .done)
def c10144 : Cut := ⟨10144,[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f10144 : AnnotatedLeaf := [⟨⟨253952578921822,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15679887041872217,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13699262002194842,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33938022903461419,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8486469511477634,[0, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t10144 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done .done))
def c10152 : Cut := ⟨10152,[(66026219018932111,70742377520284405),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f10152 : AnnotatedLeaf := [⟨⟨253952578921822,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15679887041872217,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13699262002194842,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33938022903461419,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8486469511477634,[0, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t10152 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done .done))
def cuts : List Cut := [c9242,c9409,c9751,c9756,c9975,c10107,c10144,c10152]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9242,t9242,c9242.box),(f9409,t9409,c9409.box),(f9751,t9751,c9751.box),(f9756,t9756,c9756.box),(f9975,t9975,c9975.box),(f10107,t10107,c10107.box),(f10144,t10144,c10144.box),(f10152,t10152,c10152.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9242 : FifthStrict.CornerKernel.rawCheck f9242 t9242 c9242.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9242 : StrictCut c9242 := physical c9242 f9242 t9242 check9242
theorem check9409 : FifthStrict.CornerKernel.rawCheck f9409 t9409 c9409.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9409 : StrictCut c9409 := physical c9409 f9409 t9409 check9409
theorem check9751 : FifthStrict.CornerKernel.rawCheck f9751 t9751 c9751.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9751 : StrictCut c9751 := physical c9751 f9751 t9751 check9751
theorem check9756 : FifthStrict.CornerKernel.rawCheck f9756 t9756 c9756.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9756 : StrictCut c9756 := physical c9756 f9756 t9756 check9756
theorem check9975 : FifthStrict.CornerKernel.rawCheck f9975 t9975 c9975.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9975 : StrictCut c9975 := physical c9975 f9975 t9975 check9975
theorem check10107 : FifthStrict.CornerKernel.rawCheck f10107 t10107 c10107.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10107 : StrictCut c10107 := physical c10107 f10107 t10107 check10107
theorem check10144 : FifthStrict.CornerKernel.rawCheck f10144 t10144 c10144.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10144 : StrictCut c10144 := physical c10144 f10144 t10144 check10144
theorem check10152 : FifthStrict.CornerKernel.rawCheck f10152 t10152 c10152.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10152 : StrictCut c10152 := physical c10152 f10152 t10152 check10152
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9242
  · exact area9409
  · exact area9751
  · exact area9756
  · exact area9975
  · exact area10107
  · exact area10144
  · exact area10152
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0376
