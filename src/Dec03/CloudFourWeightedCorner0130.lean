import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0130
def c30064 : Cut := ⟨30064,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-1076360310941549)]⟩
def f30064 : AnnotatedLeaf := [⟨⟨31091919906502211,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22739446615713750,[0, 6, 2, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨15676580303201929,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2549647212510043,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t30064 : CornerProof.Search := (.branch (2,3) .done .done)
def c30066 : Cut := ⟨30066,[(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f30066 : AnnotatedLeaf := [⟨⟨14140435602658675,[8, 12, 0, 2, 6, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10100985820008499,[4, 12, 0, 2, 6, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨28063627359343031,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19752545255917730,[8, 12, 9, 6, 10, 1, 7]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t30066 : CornerProof.Search := (.branch (1,1) .done .done)
def c30134 : Cut := ⟨30134,[(11790396253380733,14148475504056880),(431528502873734856,445676978377791737),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-13598483966856393),(10763603109415485,14690092745560277),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]⟩
def f30134 : AnnotatedLeaf := [⟨⟨1456018299157305,[8, 12, 9, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨47013994523868650,[8, 9, 2, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6619913726326682,[9, 2, 6, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16967667488575297,[9, 2, 6, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t30134 : CornerProof.Search := (.branch (1,0) .done .done)
def c30136 : Cut := ⟨30136,[(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f30136 : AnnotatedLeaf := [⟨⟨20760467754513265,[4, 0, 2, 6, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨6561277658373130,[2, 6, 10, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21642196613730021,[8, 9, 2, 10, 1, 11, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23093652011311518,[2, 1, 4, 0, 5]⟩,.terminal⟩]
def t30136 : CornerProof.Search := (.branch (0,0) .done .done)
def c30138 : Cut := ⟨30138,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f30138 : AnnotatedLeaf := [⟨⟨18759468680812731,[0, 6, 2, 1, 8, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19717868475570376,[0, 2, 7, 1, 8, 5]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26998568634573043,[2, 7, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6581688246971783,[0, 6, 2, 1, 5]⟩,.terminal⟩]
def t30138 : CornerProof.Search := (.branch (1,3) .done .done)
def c30172 : Cut := ⟨30172,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f30172 : AnnotatedLeaf := [⟨⟨10591580375456710,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨28356166735624244,[2, 7, 10, 1, 11, 8, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨32561978195512243,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨547868731334737,[2, 7, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t30172 : CornerProof.Search := (.branch (1,0) .done .done)
def c30188 : Cut := ⟨30188,[(68384298269608258,69563337894946331),(341331971535372243,343100530973379353),(0,10611356628042660),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-1076360310941549)]⟩
def f30188 : AnnotatedLeaf := [⟨⟨23749501425868544,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8174202378967265,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11923529632892665,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨28210360600199460,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t30188 : CornerProof.Search := (.branch (1,0) .done .done)
def c30239 : Cut := ⟨30239,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-9687242798473938,-9149062643003164),(-2039772595028460,-1359848396685640),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f30239 : AnnotatedLeaf := [⟨⟨26479912655320602,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12596157789757231,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16448491947071273,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16533031645778827,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t30239 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c30064,c30066,c30134,c30136,c30138,c30172,c30188,c30239]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30064,t30064,c30064.box),(f30066,t30066,c30066.box),(f30134,t30134,c30134.box),(f30136,t30136,c30136.box),(f30138,t30138,c30138.box),(f30172,t30172,c30172.box),(f30188,t30188,c30188.box),(f30239,t30239,c30239.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30064 : FifthStrict.CornerKernel.rawCheck f30064 t30064 c30064.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30064 : StrictCut c30064 := physical c30064 f30064 t30064 check30064
theorem check30066 : FifthStrict.CornerKernel.rawCheck f30066 t30066 c30066.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30066 : StrictCut c30066 := physical c30066 f30066 t30066 check30066
theorem check30134 : FifthStrict.CornerKernel.rawCheck f30134 t30134 c30134.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30134 : StrictCut c30134 := physical c30134 f30134 t30134 check30134
theorem check30136 : FifthStrict.CornerKernel.rawCheck f30136 t30136 c30136.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30136 : StrictCut c30136 := physical c30136 f30136 t30136 check30136
theorem check30138 : FifthStrict.CornerKernel.rawCheck f30138 t30138 c30138.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30138 : StrictCut c30138 := physical c30138 f30138 t30138 check30138
theorem check30172 : FifthStrict.CornerKernel.rawCheck f30172 t30172 c30172.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30172 : StrictCut c30172 := physical c30172 f30172 t30172 check30172
theorem check30188 : FifthStrict.CornerKernel.rawCheck f30188 t30188 c30188.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30188 : StrictCut c30188 := physical c30188 f30188 t30188 check30188
theorem check30239 : FifthStrict.CornerKernel.rawCheck f30239 t30239 c30239.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30239 : StrictCut c30239 := physical c30239 f30239 t30239 check30239
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30064
  · exact area30066
  · exact area30134
  · exact area30136
  · exact area30138
  · exact area30172
  · exact area30188
  · exact area30239
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0130
