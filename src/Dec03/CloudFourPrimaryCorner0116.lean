import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0116
def c8021 : Cut := ⟨8021,[(66026219018932111,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8021 : AnnotatedLeaf := [⟨⟨38449706960055296,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨6089421217411072,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨4269863649628160,[6, 2, 7, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨23248602210833408,[0, 9, 6, 2, 7, 1, 4]⟩,.terminal⟩]
def t8021 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (2,3) .done .done)))
def c8051 : Cut := ⟨8051,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-560573493969941)]⟩
def f8051 : AnnotatedLeaf := [⟨⟨8920247818202112,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨9489814263810304,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨46003394429077504,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨7644137526838016,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩]
def t8051 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)
def c8393 : Cut := ⟨8393,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9614745653112377),(-5439393586742557,-4079545190056918),(-2152720621883098,-752776317427008)]⟩
def f8393 : AnnotatedLeaf := [⟨⟨3073983452621312,[6, 2, 1, 11, 12, 0, 9]⟩,.terminal⟩,⟨⟨12120659984014592,[6, 2, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨55651497067055104,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨1211453534236928,[9, 6, 2, 1, 12, 0]⟩,.terminal⟩]
def t8393 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (2,1) .done .done)))
def c8848 : Cut := ⟨8848,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-8072702332061615,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f8848 : AnnotatedLeaf := [⟨⟨6535564945786624,[0, 6, 2, 10, 1, 12, 4]⟩,.terminal⟩,⟨⟨47007910511586816,[0, 6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨16561472762543872,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1952645818010624,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩]
def t8848 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (2,0) .done .done)))
def c9309 : Cut := ⟨9309,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f9309 : AnnotatedLeaf := [⟨⟨15644300157191680,[4, 6, 2, 1, 3]⟩,.terminal⟩,⟨⟨37676977322191360,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨17508547287857920,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨1227769270686976,[6, 2, 10, 1, 11, 12, 4]⟩,.terminal⟩]
def t9309 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
def c9888 : Cut := ⟨9888,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f9888 : AnnotatedLeaf := [⟨⟨33456491111609856,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨17494032906964224,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨12841463822283264,[6, 2, 7, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨8265606197070592,[6, 2, 1, 8, 5, 4, 0]⟩,.terminal⟩]
def t9888 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (0,1) .done .done) .done) .done)
def c9900 : Cut := ⟨9900,[(56593902016227524,61310060517579817),(88427971900355503,91965090776369723),(0,3537118876014220),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f9900 : AnnotatedLeaf := [⟨⟨39705503768061440,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨12645234679247616,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨10255898313874176,[7, 0, 8, 2, 5, 1]⟩,.terminal⟩,⟨⟨9450957276744704,[0, 2, 1, 3, 7]⟩,.terminal⟩]
def t9900 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (0,3) .done .done) .done) .done)
def c9914 : Cut := ⟨9914,[(56593902016227524,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f9914 : AnnotatedLeaf := [⟨⟨39705503768061440,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨12645234679247616,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨10255898313874176,[7, 0, 8, 2, 5, 1]⟩,.terminal⟩,⟨⟨9450957276744704,[0, 2, 1, 3, 7]⟩,.terminal⟩]
def t9914 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (0,3) .done .done) .done) .done)
def cuts : List Cut := [c8021,c8051,c8393,c8848,c9309,c9888,c9900,c9914]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8021,t8021,c8021.box),(f8051,t8051,c8051.box),(f8393,t8393,c8393.box),(f8848,t8848,c8848.box),(f9309,t9309,c9309.box),(f9888,t9888,c9888.box),(f9900,t9900,c9900.box),(f9914,t9914,c9914.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8021 : FifthStrict.CornerKernel.rawCheck f8021 t8021 c8021.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8021 : StrictCut c8021 := physical c8021 f8021 t8021 check8021
theorem check8051 : FifthStrict.CornerKernel.rawCheck f8051 t8051 c8051.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8051 : StrictCut c8051 := physical c8051 f8051 t8051 check8051
theorem check8393 : FifthStrict.CornerKernel.rawCheck f8393 t8393 c8393.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8393 : StrictCut c8393 := physical c8393 f8393 t8393 check8393
theorem check8848 : FifthStrict.CornerKernel.rawCheck f8848 t8848 c8848.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8848 : StrictCut c8848 := physical c8848 f8848 t8848 check8848
theorem check9309 : FifthStrict.CornerKernel.rawCheck f9309 t9309 c9309.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9309 : StrictCut c9309 := physical c9309 f9309 t9309 check9309
theorem check9888 : FifthStrict.CornerKernel.rawCheck f9888 t9888 c9888.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9888 : StrictCut c9888 := physical c9888 f9888 t9888 check9888
theorem check9900 : FifthStrict.CornerKernel.rawCheck f9900 t9900 c9900.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9900 : StrictCut c9900 := physical c9900 f9900 t9900 check9900
theorem check9914 : FifthStrict.CornerKernel.rawCheck f9914 t9914 c9914.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9914 : StrictCut c9914 := physical c9914 f9914 t9914 check9914
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8021
  · exact area8051
  · exact area8393
  · exact area8848
  · exact area9309
  · exact area9888
  · exact area9900
  · exact area9914
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0116
