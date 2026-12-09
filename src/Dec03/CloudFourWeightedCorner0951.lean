import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0951
def c11409 : Cut := ⟨11409,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f11409 : AnnotatedLeaf := [⟨⟨25405963031187593,[0, 2, 1, 11, 8, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26093276537640618,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7307315935677968,[2, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9655092501454064,[2, 10, 1, 11, 5, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3595946031967691,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t11409 : CornerProof.Search := (.branch (0,0) .done (.branch (2,0) (.branch (1,0) .done (.branch (1,1) (.branch (1,3) (.branch (0,3) .done .done) .done) .done)) .done))
def c11991 : Cut := ⟨11991,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f11991 : AnnotatedLeaf := [⟨⟨2085451038796207,[2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17361449269625646,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27180383374041795,[0, 9, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11111888878511791,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14318421476952494,[0, 2, 7, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t11991 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (1,0) (.branch (0,3) .done (.branch (0,1) (.branch (1,3) .done .done) .done)) .done) .done) .done)
def c12549 : Cut := ⟨12549,[(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(0,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,0),(2152720621883097,6458161865649291)]⟩
def f12549 : AnnotatedLeaf := [⟨⟨14135802169387284,[2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18202848141095991,[0, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8206556230516092,[9, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6319323311069644,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25193064185858922,[2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t12549 : CornerProof.Search := (.branch (0,0) .done (.branch (2,3) (.branch (1,3) .done (.branch (2,0) (.branch (1,0) (.branch (0,3) .done .done) .done) .done)) .done))
def c13307 : Cut := ⟨13307,[(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f13307 : AnnotatedLeaf := [⟨⟨16223089684248231,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3597599901463649,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21722148693735508,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18053083223355081,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12461672535125464,[0, 9, 8, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t13307 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) (.branch (1,0) .done (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)) .done))
def c15450 : Cut := ⟨15450,[(0,2358079250676146),(433297062311741966,435065621749749076),(0,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,6458161865649291)]⟩
def f15450 : AnnotatedLeaf := [⟨⟨3756536828632349,[4, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2389422540480692,[8, 0, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23211963279811146,[8, 9, 6, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25118221493753834,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17581449895249912,[0, 6, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t15450 : CornerProof.Search := (.branch (2,3) (.branch (0,3) (.branch (2,0) .done .done) .done) (.branch (0,0) .done (.branch (0,3) (.branch (2,0) .done .done) .done)))
def c16013 : Cut := ⟨16013,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]⟩
def f16013 : AnnotatedLeaf := [⟨⟨1055947547472108,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29766693346283149,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10292520319381850,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1511772934601746,[0, 6, 2, 10, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29430659890189081,[0, 9, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t16013 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) (.branch (2,1) (.branch (0,1) (.branch (0,3) .done .done) .done) .done) .done) .done))
def c16347 : Cut := ⟨16347,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-8610882487532389,0)]⟩
def f16347 : AnnotatedLeaf := [⟨⟨26106306856485685,[0, 9, 5, 1, 7]⟩,.terminal⟩,⟨⟨12105835405942687,[5, 10, 1, 7, 0]⟩,.terminal⟩,⟨⟨11649721716379303,[0, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16017685460994762,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨6178044598125497,[0, 5, 1, 7, 12]⟩,.terminal⟩]
def t16347 : CornerProof.Search := (.branch (1,0) (.branch (2,1) .done (.branch (1,1) .done (.branch (1,3) .done .done))) (.branch (1,1) .done (.branch (1,3) .done .done)))
def c16623 : Cut := ⟨16623,[(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-8879972565267777,-8610882487532389),(10198862975142293,10878787173485113),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f16623 : AnnotatedLeaf := [⟨⟨16253525947309160,[0, 9, 6, 2, 10, 3, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨21613393536039595,[0, 9, 6, 7, 3, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1969766896993723,[0, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17992328079054029,[0, 6, 7, 10, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨14228579578531427,[0, 9, 2, 3, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t16623 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) (.branch (0,1) .done (.branch (2,0) .done (.branch (1,3) .done .done))) .done)))
def cuts : List Cut := [c11409,c11991,c12549,c13307,c15450,c16013,c16347,c16623]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11409,t11409,c11409.box),(f11991,t11991,c11991.box),(f12549,t12549,c12549.box),(f13307,t13307,c13307.box),(f15450,t15450,c15450.box),(f16013,t16013,c16013.box),(f16347,t16347,c16347.box),(f16623,t16623,c16623.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11409 : FifthStrict.CornerKernel.rawCheck f11409 t11409 c11409.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11409 : StrictCut c11409 := physical c11409 f11409 t11409 check11409
theorem check11991 : FifthStrict.CornerKernel.rawCheck f11991 t11991 c11991.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11991 : StrictCut c11991 := physical c11991 f11991 t11991 check11991
theorem check12549 : FifthStrict.CornerKernel.rawCheck f12549 t12549 c12549.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12549 : StrictCut c12549 := physical c12549 f12549 t12549 check12549
theorem check13307 : FifthStrict.CornerKernel.rawCheck f13307 t13307 c13307.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13307 : StrictCut c13307 := physical c13307 f13307 t13307 check13307
theorem check15450 : FifthStrict.CornerKernel.rawCheck f15450 t15450 c15450.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15450 : StrictCut c15450 := physical c15450 f15450 t15450 check15450
theorem check16013 : FifthStrict.CornerKernel.rawCheck f16013 t16013 c16013.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16013 : StrictCut c16013 := physical c16013 f16013 t16013 check16013
theorem check16347 : FifthStrict.CornerKernel.rawCheck f16347 t16347 c16347.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16347 : StrictCut c16347 := physical c16347 f16347 t16347 check16347
theorem check16623 : FifthStrict.CornerKernel.rawCheck f16623 t16623 c16623.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16623 : StrictCut c16623 := physical c16623 f16623 t16623 check16623
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11409
  · exact area11991
  · exact area12549
  · exact area13307
  · exact area15450
  · exact area16013
  · exact area16347
  · exact area16623
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0951
