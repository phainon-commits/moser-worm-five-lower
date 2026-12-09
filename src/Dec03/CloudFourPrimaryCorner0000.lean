import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0000
def c263 : Cut := ⟨263,[(66026219018932111,70742377520284405),(17685594380071100,21222713256085320),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-10359917732640563),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f263 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 4]⟩,.terminal⟩]
def t263 : CornerProof.Search := (.branch (2,3) .done .done)
def c275 : Cut := ⟨275,[(73100456770960552,74279496396298625),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-14067394076314596,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f275 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t275 : CornerProof.Search := (.branch (2,1) .done .done)
def c304 : Cut := ⟨304,[(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(5381801554707742,5919981710178516),(-21757574346970227,-16318180760227671),(8610882487532388,12176867260129486),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]⟩
def f304 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 4, 7, 8]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩]
def t304 : CornerProof.Search := (.branch (1,0) .done .done)
def c305 : Cut := ⟨305,[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12681647279611800),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f305 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t305 : CornerProof.Search := (.branch (2,0) .done .done)
def c306 : Cut := ⟨306,[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(2700521907309815,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,10468386028945857),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f306 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t306 : CornerProof.Search := (.branch (2,0) .done .done)
def c356 : Cut := ⟨356,[(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5175311872080775),(2719696793371278,4079545190056917),(-10527915689684350,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f356 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t356 : CornerProof.Search := (.branch (1,1) .done .done)
def c379 : Cut := ⟨379,[(63078619955586927,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-5919981710178518,-5650891632443131),(5439393586742556,6799241983428195),(-9542716161536125,-8610882487532389),(0,2719696793371278),(-2152720621883098,-606740073894101)]⟩
def f379 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t379 : CornerProof.Search := (.branch (1,1) .done .done)
def c404 : Cut := ⟨404,[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-7961591683782951,-4305441243766195),(10878787173485113,16318180760227669),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]⟩
def f404 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 7, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t404 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c263,c275,c304,c305,c306,c356,c379,c404]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f263,t263,c263.box),(f275,t275,c275.box),(f304,t304,c304.box),(f305,t305,c305.box),(f306,t306,c306.box),(f356,t356,c356.box),(f379,t379,c379.box),(f404,t404,c404.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check263 : FifthStrict.CornerKernel.rawCheck f263 t263 c263.box = true := check_of_batch batchCheckOK 0 rfl
theorem area263 : StrictCut c263 := physical c263 f263 t263 check263
theorem check275 : FifthStrict.CornerKernel.rawCheck f275 t275 c275.box = true := check_of_batch batchCheckOK 1 rfl
theorem area275 : StrictCut c275 := physical c275 f275 t275 check275
theorem check304 : FifthStrict.CornerKernel.rawCheck f304 t304 c304.box = true := check_of_batch batchCheckOK 2 rfl
theorem area304 : StrictCut c304 := physical c304 f304 t304 check304
theorem check305 : FifthStrict.CornerKernel.rawCheck f305 t305 c305.box = true := check_of_batch batchCheckOK 3 rfl
theorem area305 : StrictCut c305 := physical c305 f305 t305 check305
theorem check306 : FifthStrict.CornerKernel.rawCheck f306 t306 c306.box = true := check_of_batch batchCheckOK 4 rfl
theorem area306 : StrictCut c306 := physical c306 f306 t306 check306
theorem check356 : FifthStrict.CornerKernel.rawCheck f356 t356 c356.box = true := check_of_batch batchCheckOK 5 rfl
theorem area356 : StrictCut c356 := physical c356 f356 t356 check356
theorem check379 : FifthStrict.CornerKernel.rawCheck f379 t379 c379.box = true := check_of_batch batchCheckOK 6 rfl
theorem area379 : StrictCut c379 := physical c379 f379 t379 check379
theorem check404 : FifthStrict.CornerKernel.rawCheck f404 t404 c404.box = true := check_of_batch batchCheckOK 7 rfl
theorem area404 : StrictCut c404 := physical c404 f404 t404 check404
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area263
  · exact area275
  · exact area304
  · exact area305
  · exact area306
  · exact area356
  · exact area379
  · exact area404
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0000
