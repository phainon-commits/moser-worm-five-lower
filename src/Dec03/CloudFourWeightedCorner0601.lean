import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0601
def c33703 : Cut := ⟨33703,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33703 : AnnotatedLeaf := [⟨⟨18438724909745533,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16211746849763102,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14878687630405176,[2, 7, 10, 1, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨17268335852880747,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨5260098795133374,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t33703 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)
def c33900 : Cut := ⟨33900,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f33900 : AnnotatedLeaf := [⟨⟨33947229706423987,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15515468586674503,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨892554574197948,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15385664829537917,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6316676341093579,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def t33900 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done (.branch (1,3) .done .done)))
def c34314 : Cut := ⟨34314,[(66026219018932111,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8359317176954996,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,0)]⟩
def f34314 : AnnotatedLeaf := [⟨⟨13423701080181694,[0, 2, 3, 11, 7, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨4401257455938783,[0, 9, 2, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29000063625114442,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14565928302226817,[0, 9, 5, 1, 3, 11, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10666643574466197,[0, 9, 8, 5, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t34314 : CornerProof.Search := (.branch (0,0) (.branch (2,1) (.branch (1,0) .done .done) .done) .done)
def c2529 : Cut := ⟨2529,[(66026219018932111,70742377520284405),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f2529 : AnnotatedLeaf := [⟨⟨6649893281676268,[0, 9, 8, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4642855318719172,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨42870452383631608,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3484428326855878,[0, 9, 7, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨9839271774033330,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4570692953011676,[0, 9, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t2529 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (1,0) .done .done)))
def c2530 : Cut := ⟨2530,[(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-8610882487532389),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
def f2530 : AnnotatedLeaf := [⟨⟨5470001346846859,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6558068278630997,[0, 7, 8, 1, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨731120632518007,[0, 9, 8, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12387823432722893,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨37341558768335973,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9569021578873204,[0, 8, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t2530 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,1) .done .done)))
def c2627 : Cut := ⟨2627,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f2627 : AnnotatedLeaf := [⟨⟨6091236382242441,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2868226301715491,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨3972291388470336,[0, 6, 2, 7, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6578291890916088,[0, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16922082773722993,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨35625465300860583,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2627 : CornerProof.Search := (.branch (1,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done)
def c2628 : Cut := ⟨2628,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f2628 : AnnotatedLeaf := [⟨⟨9714635853135425,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1019360087926568,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1153986371731539,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15129404477691460,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨36674974142017433,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8365233105425509,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t2628 : CornerProof.Search := (.branch (1,3) (.branch (2,1) (.branch (0,3) .done .done) .done) .done)
def c2658 : Cut := ⟨2658,[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(9178976677628063,9518938776799473),(-12916323731298583,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f2658 : AnnotatedLeaf := [⟨⟨5298899508939888,[0, 9, 6, 7, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨4737950234617039,[0, 6, 7, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19563973938779938,[0, 9, 6, 7, 10, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨14935536835581741,[0, 9, 6, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7812321423372027,[0, 9, 6, 2, 10, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨19708912096637301,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t2658 : CornerProof.Search := (.branch (0,3) (.branch (0,0) (.branch (1,3) .done .done) .done) .done)
def cuts : List Cut := [c33703,c33900,c34314,c2529,c2530,c2627,c2628,c2658]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33703,t33703,c33703.box),(f33900,t33900,c33900.box),(f34314,t34314,c34314.box),(f2529,t2529,c2529.box),(f2530,t2530,c2530.box),(f2627,t2627,c2627.box),(f2628,t2628,c2628.box),(f2658,t2658,c2658.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33703 : FifthStrict.CornerKernel.rawCheck f33703 t33703 c33703.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33703 : StrictCut c33703 := physical c33703 f33703 t33703 check33703
theorem check33900 : FifthStrict.CornerKernel.rawCheck f33900 t33900 c33900.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33900 : StrictCut c33900 := physical c33900 f33900 t33900 check33900
theorem check34314 : FifthStrict.CornerKernel.rawCheck f34314 t34314 c34314.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34314 : StrictCut c34314 := physical c34314 f34314 t34314 check34314
theorem check2529 : FifthStrict.CornerKernel.rawCheck f2529 t2529 c2529.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2529 : StrictCut c2529 := physical c2529 f2529 t2529 check2529
theorem check2530 : FifthStrict.CornerKernel.rawCheck f2530 t2530 c2530.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2530 : StrictCut c2530 := physical c2530 f2530 t2530 check2530
theorem check2627 : FifthStrict.CornerKernel.rawCheck f2627 t2627 c2627.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2627 : StrictCut c2627 := physical c2627 f2627 t2627 check2627
theorem check2628 : FifthStrict.CornerKernel.rawCheck f2628 t2628 c2628.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2628 : StrictCut c2628 := physical c2628 f2628 t2628 check2628
theorem check2658 : FifthStrict.CornerKernel.rawCheck f2658 t2658 c2658.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2658 : StrictCut c2658 := physical c2658 f2658 t2658 check2658
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33703
  · exact area33900
  · exact area34314
  · exact area2529
  · exact area2530
  · exact area2627
  · exact area2628
  · exact area2658
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0601
