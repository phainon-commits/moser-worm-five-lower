import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0845
def c26033 : Cut := ⟨26033,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-5439393586742557,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f26033 : AnnotatedLeaf := [⟨⟨30188336772529015,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19226270908232012,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16682955180337299,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5960031176829609,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26033 : CornerProof.Search := (.branch (2,3) (.branch (1,1) (.branch (0,3) .done (.branch (0,0) .done (.branch (2,1) .done .done))) .done) .done)
def c26201 : Cut := ⟨26201,[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,10611356628042660),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-10188025783214967,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f26201 : AnnotatedLeaf := [⟨⟨22827533588488137,[0, 9, 5, 10, 11, 7, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24215328623689256,[0, 9, 5, 10, 3, 7, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18207900837797831,[0, 2, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6806830987952710,[0, 5, 10, 11, 7, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t26201 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done (.branch (1,0) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)) .done)
def c26224 : Cut := ⟨26224,[(66026219018932111,67205258644270184),(83122293586334172,84890853024341283),(0,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26224 : AnnotatedLeaf := [⟨⟨20879389353167578,[0, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16328890680429527,[0, 8, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩,⟨⟨10991891583333212,[0, 9, 2, 10, 1, 11, 3, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23857422420997617,[0, 9, 5, 10, 1, 11, 3, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t26224 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (2,0) .done .done)))) .done)
def c26234 : Cut := ⟨26234,[(66026219018932111,70742377520284405),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,16318180760227669),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(1359848396685639,4079545190056917),(-4305441243766195,-11497509704691)]⟩
def f26234 : AnnotatedLeaf := [⟨⟨12358268073779514,[0, 8, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10433516062154210,[0, 9, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17413594396069539,[0, 9, 5, 1, 7, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31852215505924671,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26234 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done (.branch (2,0) .done (.branch (2,1) .done .done)))) .done)
def c26282 : Cut := ⟨26282,[(61310060517579817,63668139768255964),(84890853024341283,90196531338362613),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f26282 : AnnotatedLeaf := [⟨⟨20436559913410650,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨702147715107237,[0, 9, 5, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨31718152640447483,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19200733768962564,[0, 2, 10, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t26282 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done (.branch (2,3) .done (.branch (0,0) (.branch (2,0) .done .done) .done))) .done)
def c26330 : Cut := ⟨26330,[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f26330 : AnnotatedLeaf := [⟨⟨11507093376205919,[4, 7, 0, 2, 8, 5, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨31466670443742686,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22897834058165750,[7, 0, 2, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨6185996159813579,[4, 7, 9, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩]
def t26330 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (1,3) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)))
def c26354 : Cut := ⟨26354,[(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,21222713256085320),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4245901494964536,0)]⟩
def f26354 : AnnotatedLeaf := [⟨⟨17113273026755366,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23233982616163274,[4, 0, 9, 5, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29369946077637816,[0, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2340392317371478,[0, 2, 5, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t26354 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done (.branch (1,0) .done (.branch (1,3) .done (.branch (2,3) .done .done)))) .done)
def c26514 : Cut := ⟨26514,[(66026219018932111,70742377520284405),(205152894808824767,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-12916323731298583,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]⟩
def f26514 : AnnotatedLeaf := [⟨⟨3125325419342215,[0, 7, 2, 1, 11, 5, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14850998073622909,[0, 2, 1, 11, 6]⟩,.terminal⟩,⟨⟨17105450615575069,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36975819929387741,[0, 7, 8, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t26514 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) (.branch (0,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done)) .done))
def cuts : List Cut := [c26033,c26201,c26224,c26234,c26282,c26330,c26354,c26514]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26033,t26033,c26033.box),(f26201,t26201,c26201.box),(f26224,t26224,c26224.box),(f26234,t26234,c26234.box),(f26282,t26282,c26282.box),(f26330,t26330,c26330.box),(f26354,t26354,c26354.box),(f26514,t26514,c26514.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26033 : FifthStrict.CornerKernel.rawCheck f26033 t26033 c26033.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26033 : StrictCut c26033 := physical c26033 f26033 t26033 check26033
theorem check26201 : FifthStrict.CornerKernel.rawCheck f26201 t26201 c26201.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26201 : StrictCut c26201 := physical c26201 f26201 t26201 check26201
theorem check26224 : FifthStrict.CornerKernel.rawCheck f26224 t26224 c26224.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26224 : StrictCut c26224 := physical c26224 f26224 t26224 check26224
theorem check26234 : FifthStrict.CornerKernel.rawCheck f26234 t26234 c26234.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26234 : StrictCut c26234 := physical c26234 f26234 t26234 check26234
theorem check26282 : FifthStrict.CornerKernel.rawCheck f26282 t26282 c26282.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26282 : StrictCut c26282 := physical c26282 f26282 t26282 check26282
theorem check26330 : FifthStrict.CornerKernel.rawCheck f26330 t26330 c26330.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26330 : StrictCut c26330 := physical c26330 f26330 t26330 check26330
theorem check26354 : FifthStrict.CornerKernel.rawCheck f26354 t26354 c26354.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26354 : StrictCut c26354 := physical c26354 f26354 t26354 check26354
theorem check26514 : FifthStrict.CornerKernel.rawCheck f26514 t26514 c26514.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26514 : StrictCut c26514 := physical c26514 f26514 t26514 check26514
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26033
  · exact area26201
  · exact area26224
  · exact area26234
  · exact area26282
  · exact area26330
  · exact area26354
  · exact area26514
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0845
