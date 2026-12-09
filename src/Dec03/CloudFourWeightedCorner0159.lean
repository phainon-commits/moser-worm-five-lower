import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0159
def c16944 : Cut := ⟨16944,[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f16944 : AnnotatedLeaf := [⟨⟨1832767322301751,[4, 8, 2, 5, 10, 1]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨31552128268846801,[7, 0, 2, 5, 10, 1, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨7260512582795295,[9, 5, 1, 4, 12]⟩,.terminal⟩,⟨⟨11275594364678739,[7, 12, 2, 5, 1, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨20136591499305348,[4, 8, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t16944 : CornerProof.Search := (.branch (0,0) .done .done)
def c16946 : Cut := ⟨16946,[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12724814822472101),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f16946 : AnnotatedLeaf := [⟨⟨1832767322301751,[4, 8, 2, 5, 10, 1]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨31552128268846801,[7, 0, 2, 5, 10, 1, 6]⟩,.terminal⟩,⟨⟨7260512582795295,[9, 5, 1, 4, 12]⟩,.terminal⟩,⟨⟨11275594364678739,[7, 12, 2, 5, 1, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨20136591499305348,[4, 8, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t16946 : CornerProof.Search := (.branch (1,3) .done .done)
def c17071 : Cut := ⟨17071,[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(17678029156913308,17848010206499012),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11641921049479134,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f17071 : AnnotatedLeaf := [⟨⟨782493733899378,[0, 9, 5, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43336128302909466,[5, 10, 3, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2747018799245045,[0, 9, 2, 10, 3, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6288982668466440,[0, 9, 5, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18902970533407605,[0, 9, 2, 10, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17071 : CornerProof.Search := (.branch (1,0) .done .done)
def c17322 : Cut := ⟨17322,[(56593902016227524,63668139768255964),(206921454246831877,207805733965835432),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,4079545190056917),(-7534522176590841,-5381801554707744),(679924198342819,1359848396685639),(-2152720621883098,0)]⟩
def f17322 : AnnotatedLeaf := [⟨⟨18760799152227717,[0, 9, 8, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7709976573698100,[0, 7, 8, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10707703483384136,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16566203270570390,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18312911558047590,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17322 : CornerProof.Search := (.branch (0,0) .done .done)
def c17395 : Cut := ⟨17395,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(4421398595017775,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f17395 : AnnotatedLeaf := [⟨⟨781604038785791,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9592417814966191,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13281442874938089,[0, 9, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨26075435725875174,[2, 7, 10, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22326693583362689,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17395 : CornerProof.Search := (.branch (2,3) .done .done)
def c17467 : Cut := ⟨17467,[(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f17467 : AnnotatedLeaf := [⟨⟨5864746315891967,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7281263721445074,[0, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22727819956072722,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7580682047578072,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28603081996940099,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17467 : CornerProof.Search := (.branch (0,3) .done .done)
def c17526 : Cut := ⟨17526,[(66026219018932111,67205258644270184),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f17526 : AnnotatedLeaf := [⟨⟨9171573282093849,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨23489247003075339,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11898773574120285,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨3519472528874864,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23978527649763596,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t17526 : CornerProof.Search := (.branch (2,1) .done .done)
def c17686 : Cut := ⟨17686,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,14148475504056880),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-1076360310941549)]⟩
def f17686 : AnnotatedLeaf := [⟨⟨9400814510691519,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8653473497582792,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25923294618860185,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21118362599186843,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨6961648811606594,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t17686 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c16944,c16946,c17071,c17322,c17395,c17467,c17526,c17686]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16944,t16944,c16944.box),(f16946,t16946,c16946.box),(f17071,t17071,c17071.box),(f17322,t17322,c17322.box),(f17395,t17395,c17395.box),(f17467,t17467,c17467.box),(f17526,t17526,c17526.box),(f17686,t17686,c17686.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16944 : FifthStrict.CornerKernel.rawCheck f16944 t16944 c16944.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16944 : StrictCut c16944 := physical c16944 f16944 t16944 check16944
theorem check16946 : FifthStrict.CornerKernel.rawCheck f16946 t16946 c16946.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16946 : StrictCut c16946 := physical c16946 f16946 t16946 check16946
theorem check17071 : FifthStrict.CornerKernel.rawCheck f17071 t17071 c17071.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17071 : StrictCut c17071 := physical c17071 f17071 t17071 check17071
theorem check17322 : FifthStrict.CornerKernel.rawCheck f17322 t17322 c17322.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17322 : StrictCut c17322 := physical c17322 f17322 t17322 check17322
theorem check17395 : FifthStrict.CornerKernel.rawCheck f17395 t17395 c17395.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17395 : StrictCut c17395 := physical c17395 f17395 t17395 check17395
theorem check17467 : FifthStrict.CornerKernel.rawCheck f17467 t17467 c17467.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17467 : StrictCut c17467 := physical c17467 f17467 t17467 check17467
theorem check17526 : FifthStrict.CornerKernel.rawCheck f17526 t17526 c17526.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17526 : StrictCut c17526 := physical c17526 f17526 t17526 check17526
theorem check17686 : FifthStrict.CornerKernel.rawCheck f17686 t17686 c17686.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17686 : StrictCut c17686 := physical c17686 f17686 t17686 check17686
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16944
  · exact area16946
  · exact area17071
  · exact area17322
  · exact area17395
  · exact area17467
  · exact area17526
  · exact area17686
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0159
