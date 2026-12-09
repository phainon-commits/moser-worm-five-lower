import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0195
def c2362 : Cut := ⟨2362,[(73100456770960552,75458536021636699),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f2362 : AnnotatedLeaf := [⟨⟨40560608169194752,[7, 10, 1, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6845690047457280,[7, 10, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11594207575945728,[7, 10, 1, 3, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1555127370772736,[10, 1, 3, 4, 12, 0, 6, 2, 7]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4874974630787072,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6626986243770368,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩]
def t2362 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done .done) .done))))
def c14883 : Cut := ⟨14883,[(62489100142917890,63668139768255964),(313035020527258482,313919300246262037),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-7534522176590841,-7265432098855454),(8159090380113834,8499052479285243),(-11301783264886261,-11032693187150874),(2379734694199868,2719696793371278),(-2421810699618486,-2152720621883098)]⟩
def f14883 : AnnotatedLeaf := [⟨⟨12343372482124800,[9, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24388198725898752,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9312560544242432,[9, 2, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10684834374925056,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨7359812416037632,[12, 0, 9, 6, 7, 10, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7968815494699264,[12, 0, 9, 6, 2, 10, 3, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩]
def t14883 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done (.branch (0,3) .done (.branch (0,0) (.branch (1,3) .done .done) .done))))
def c14885 : Cut := ⟨14885,[(62489100142917890,63668139768255964),(313035020527258482,313919300246262037),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(8159090380113834,8499052479285243),(-11032693187150874,-10763603109415486),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f14885 : AnnotatedLeaf := [⟨⟨12343372482124800,[9, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24388198725898752,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9312560544242432,[9, 2, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10684834374925056,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨7359812416037632,[12, 0, 9, 6, 7, 10, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7968815494699264,[12, 0, 9, 6, 2, 10, 3, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩]
def t14885 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done (.branch (0,3) .done (.branch (0,0) (.branch (1,3) .done .done) .done))))
def c23096 : Cut := ⟨23096,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f23096 : AnnotatedLeaf := [⟨⟨8993821321228288,[7, 12, 0, 9, 8, 2, 5, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨17847235527517952,[10, 1, 3, 7, 12, 0, 9, 8, 2, 5]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨11248751224945408,[10, 1, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24829792335472896,[10, 1, 11, 7, 12, 0, 9, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨717915358517248,[10, 1, 11, 7, 12, 0, 9, 8, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8420078270246144,[3, 7, 12, 0, 9, 8, 2, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t23096 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (1,0) (.branch (0,1) (.branch (2,3) .done .done) .done) .done) .done))
def c23687 : Cut := ⟨23687,[(62489100142917890,63668139768255964),(313035020527258482,313919300246262037),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-7265432098855454,-6996342021120067),(8159090380113834,8499052479285243),(-11301783264886261,-11032693187150874),(2379734694199868,2719696793371278),(-2421810699618486,-2152720621883098)]⟩
def f23687 : AnnotatedLeaf := [⟨⟨12343372482124800,[9, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24388198725898752,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9312560544242432,[9, 2, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10684834374925056,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨7359812416037632,[12, 0, 9, 6, 7, 10, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7968815494699264,[12, 0, 9, 6, 2, 10, 3, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩]
def t23687 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done (.branch (0,3) .done (.branch (0,0) (.branch (1,3) .done .done) .done))))
def c28769 : Cut := ⟨28769,[(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,10611356628042660),(2719696793371278,3399620991714097),(-9149062643003164,-8610882487532389),(-2039772595028460,-1359848396685640),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f28769 : AnnotatedLeaf := [⟨⟨7662620151799808,[2, 1, 11, 5, 12, 0, 6]⟩,.terminal⟩,⟨⟨13502706256067072,[2, 1, 11, 3, 8, 5, 0, 6]⟩,.terminal⟩,⟨⟨11785964830230272,[2, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨20346771705718272,[4, 0, 9, 6, 2, 10, 1, 3]⟩,.terminal⟩,⟨⟨12897165260938496,[2, 1, 3, 8, 5, 12, 0, 6]⟩,.terminal⟩,⟨⟨5862365833174016,[1, 3, 4, 0, 9, 6, 2]⟩,.terminal⟩]
def t28769 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) (.branch (0,1) (.branch (1,3) .done .done) .done) .done) .done))
def c355 : Cut := ⟨355,[(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16998104958570488,17168086008156193),(-7534522176590841,-6458161865649292),(5099431487571146,5269412537156851),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]⟩
def f355 : AnnotatedLeaf := [⟨⟨15074732294816768,[10, 1, 11, 7, 12, 0, 9, 8, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19013556090672384,[3, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨3885931514450432,[0, 2, 3, 4, 12]⟩,.terminal⟩,⟨⟨14204928682487552,[0, 5, 2, 3, 4]⟩,.terminal⟩,⟨⟨1252003752292864,[0, 5, 3, 7]⟩,.terminal⟩,⟨⟨1996064598285568,[3, 7, 12, 0, 9, 8, 2]⟩,.terminal⟩,⟨⟨16630377104922368,[7, 0, 8, 2, 10, 3]⟩,.terminal⟩]
def t355 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,3) (.branch (0,3) .done (.branch (0,1) .done .done)) .done)) .done)
def c393 : Cut := ⟨393,[(64257659580925000,64847179393594037),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-10763603109415486,-9687242798473938),(2634706268578425,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f393 : AnnotatedLeaf := [⟨⟨31268850792037120,[12, 0, 9, 8, 5, 1, 3, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2284443136517888,[1, 3, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11253823204486656,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩,⟨⟨12574976761856256,[1, 7, 12, 0, 9, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1400742156678400,[7, 0, 9, 8, 2, 5, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7689221418312960,[1, 7, 12, 0, 9, 8, 2]⟩,.terminal⟩,⟨⟨5585536568038656,[9, 2, 10, 1, 3, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t393 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (0,1) (.branch (2,0) .done (.branch (2,1) .done .done)) .done)) .done)
def cuts : List Cut := [c2362,c14883,c14885,c23096,c23687,c28769,c355,c393]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2362,t2362,c2362.box),(f14883,t14883,c14883.box),(f14885,t14885,c14885.box),(f23096,t23096,c23096.box),(f23687,t23687,c23687.box),(f28769,t28769,c28769.box),(f355,t355,c355.box),(f393,t393,c393.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2362 : FifthStrict.CornerKernel.rawCheck f2362 t2362 c2362.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2362 : StrictCut c2362 := physical c2362 f2362 t2362 check2362
theorem check14883 : FifthStrict.CornerKernel.rawCheck f14883 t14883 c14883.box = true := check_of_batch batchCheckOK 1 rfl
theorem area14883 : StrictCut c14883 := physical c14883 f14883 t14883 check14883
theorem check14885 : FifthStrict.CornerKernel.rawCheck f14885 t14885 c14885.box = true := check_of_batch batchCheckOK 2 rfl
theorem area14885 : StrictCut c14885 := physical c14885 f14885 t14885 check14885
theorem check23096 : FifthStrict.CornerKernel.rawCheck f23096 t23096 c23096.box = true := check_of_batch batchCheckOK 3 rfl
theorem area23096 : StrictCut c23096 := physical c23096 f23096 t23096 check23096
theorem check23687 : FifthStrict.CornerKernel.rawCheck f23687 t23687 c23687.box = true := check_of_batch batchCheckOK 4 rfl
theorem area23687 : StrictCut c23687 := physical c23687 f23687 t23687 check23687
theorem check28769 : FifthStrict.CornerKernel.rawCheck f28769 t28769 c28769.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28769 : StrictCut c28769 := physical c28769 f28769 t28769 check28769
theorem check355 : FifthStrict.CornerKernel.rawCheck f355 t355 c355.box = true := check_of_batch batchCheckOK 6 rfl
theorem area355 : StrictCut c355 := physical c355 f355 t355 check355
theorem check393 : FifthStrict.CornerKernel.rawCheck f393 t393 c393.box = true := check_of_batch batchCheckOK 7 rfl
theorem area393 : StrictCut c393 := physical c393 f393 t393 check393
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2362
  · exact area14883
  · exact area14885
  · exact area23096
  · exact area23687
  · exact area28769
  · exact area355
  · exact area393
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0195
