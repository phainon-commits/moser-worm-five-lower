import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0159
def c2825 : Cut := ⟨2825,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f2825 : AnnotatedLeaf := [⟨⟨29177146295244800,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨8639293233443072,[6, 2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨7023034150929920,[6, 2, 10, 1, 3, 8, 5, 0]⟩,.terminal⟩,⟨⟨27218120358310144,[2, 1, 3, 8, 5, 0, 9, 6]⟩,.terminal⟩]
def t2825 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) .done (.branch (0,0) (.branch (2,0) .done .done) .done)))
def c3522 : Cut := ⟨3522,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8587549518006967,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f3522 : AnnotatedLeaf := [⟨⟨17837049952304640,[0, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨20659707664076800,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨10389716592672512,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨23171119828873984,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩]
def t3522 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,3) .done (.branch (0,1) .done .done)) .done) .done)
def c3634 : Cut := ⟨3634,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f3634 : AnnotatedLeaf := [⟨⟨62863693620340736,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨4997976749448448,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨2664110995458304,[6, 2, 10, 1, 11, 5, 4, 0]⟩,.terminal⟩,⟨⟨1531812672680448,[6, 2, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩]
def t3634 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)
def c4089 : Cut := ⟨4089,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f4089 : AnnotatedLeaf := [⟨⟨45005804932472832,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨14739459239259648,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨1582791864662784,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨10729538001532672,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t4089 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done) .done)
def c4091 : Cut := ⟨4091,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f4091 : AnnotatedLeaf := [⟨⟨45005804932472832,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨14739459239259648,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨1582791864662784,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨10729538001532672,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t4091 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done) .done)
def c4097 : Cut := ⟨4097,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f4097 : AnnotatedLeaf := [⟨⟨41253126244641024,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨13510294599334400,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨11211146423735296,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨6083026770217216,[6, 2, 1, 11, 4, 0, 9]⟩,.terminal⟩]
def t4097 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,1) (.branch (1,3) .done .done) .done) .done) .done)
def c4101 : Cut := ⟨4101,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f4101 : AnnotatedLeaf := [⟨⟨45005804932472832,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨14739459239259648,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨1582791864662784,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨10729538001532672,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t4101 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done) .done)
def c4107 : Cut := ⟨4107,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f4107 : AnnotatedLeaf := [⟨⟨45005804932472832,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨14739459239259648,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨1582791864662784,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨10729538001532672,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t4107 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done) .done)
def cuts : List Cut := [c2825,c3522,c3634,c4089,c4091,c4097,c4101,c4107]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2825,t2825,c2825.box),(f3522,t3522,c3522.box),(f3634,t3634,c3634.box),(f4089,t4089,c4089.box),(f4091,t4091,c4091.box),(f4097,t4097,c4097.box),(f4101,t4101,c4101.box),(f4107,t4107,c4107.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2825 : FifthStrict.CornerKernel.rawCheck f2825 t2825 c2825.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2825 : StrictCut c2825 := physical c2825 f2825 t2825 check2825
theorem check3522 : FifthStrict.CornerKernel.rawCheck f3522 t3522 c3522.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3522 : StrictCut c3522 := physical c3522 f3522 t3522 check3522
theorem check3634 : FifthStrict.CornerKernel.rawCheck f3634 t3634 c3634.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3634 : StrictCut c3634 := physical c3634 f3634 t3634 check3634
theorem check4089 : FifthStrict.CornerKernel.rawCheck f4089 t4089 c4089.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4089 : StrictCut c4089 := physical c4089 f4089 t4089 check4089
theorem check4091 : FifthStrict.CornerKernel.rawCheck f4091 t4091 c4091.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4091 : StrictCut c4091 := physical c4091 f4091 t4091 check4091
theorem check4097 : FifthStrict.CornerKernel.rawCheck f4097 t4097 c4097.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4097 : StrictCut c4097 := physical c4097 f4097 t4097 check4097
theorem check4101 : FifthStrict.CornerKernel.rawCheck f4101 t4101 c4101.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4101 : StrictCut c4101 := physical c4101 f4101 t4101 check4101
theorem check4107 : FifthStrict.CornerKernel.rawCheck f4107 t4107 c4107.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4107 : StrictCut c4107 := physical c4107 f4107 t4107 check4107
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2825
  · exact area3522
  · exact area3634
  · exact area4089
  · exact area4091
  · exact area4097
  · exact area4101
  · exact area4107
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0159
