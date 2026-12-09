import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0579
def c33101 : Cut := ⟨33101,[(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33101 : AnnotatedLeaf := [⟨⟨36267064316734443,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨288368510559482,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12756006104972922,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22746155105661087,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t33101 : CornerProof.Search := .done
def c33105 : Cut := ⟨33105,[(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33105 : AnnotatedLeaf := [⟨⟨22023416860999918,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨8732843280090907,[2, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨27500479563832118,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13800854333004992,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33105 : CornerProof.Search := .done
def c33109 : Cut := ⟨33109,[(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33109 : AnnotatedLeaf := [⟨⟨50531613756470312,[0, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8595740512298299,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9034426567901766,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3895813201257556,[2, 10, 1, 3, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t33109 : CornerProof.Search := .done
def c33115 : Cut := ⟨33115,[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,10611356628042660),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33115 : AnnotatedLeaf := [⟨⟨11627802012445747,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12251478287069741,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12482294901674288,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35696018836738158,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t33115 : CornerProof.Search := .done
def c33117 : Cut := ⟨33117,[(64847179393594037,65436699206263074),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5919981710178518,-5381801554707744),(-339962099171410,0),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f33117 : AnnotatedLeaf := [⟨⟨13350041992692572,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11645889765585960,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7467764202421619,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39593898077227783,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33117 : CornerProof.Search := .done
def c33122 : Cut := ⟨33122,[(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33122 : AnnotatedLeaf := [⟨⟨30974388494249204,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8865878676334709,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27505913715228894,[0, 9, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4711413152115127,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33122 : CornerProof.Search := .done
def c33130 : Cut := ⟨33130,[(56593902016227524,61310060517579817),(323646377155301142,325414936593308252),(0,7074237752028440),(10198862975142293,10878787173485113),(-4574531321501583,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f33130 : AnnotatedLeaf := [⟨⟨25888983458710303,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21350181246694082,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13176323095027738,[0, 6, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11642106237495810,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t33130 : CornerProof.Search := .done
def c33141 : Cut := ⟨33141,[(58951981266903670,61310060517579817),(304192223337222931,311266461089251372),(5305678314021330,7074237752028440),(8159090380113834,8499052479285243),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-5824213564822408),(0,2719696793371278),(-3448393264310662,0)]⟩
def f33141 : AnnotatedLeaf := [⟨⟨9096796675974068,[0, 9, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12989513782484410,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21646756036350574,[0, 9, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨28324527543118882,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t33141 : CornerProof.Search := .done
def c33144 : Cut := ⟨33144,[(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(5439393586742556,8159090380113834),(-9149062643003164,-8610882487532389),(0,5439393586742556),(-2152720621883098,0)]⟩
def f33144 : AnnotatedLeaf := [⟨⟨17520320339750995,[2, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14648835233345138,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27926224148042653,[2, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11962214316789149,[2, 7, 10, 11, 4, 0, 9]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩]
def t33144 : CornerProof.Search := .done
def c33147 : Cut := ⟨33147,[(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33147 : AnnotatedLeaf := [⟨⟨42894545603644582,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5327460545143138,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22680927202443668,[2, 7, 1, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1154660686696546,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t33147 : CornerProof.Search := .done
def c33151 : Cut := ⟨33151,[(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f33151 : AnnotatedLeaf := [⟨⟨19830294482888477,[0, 6, 7, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨6700389232615309,[0, 6, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2319138572062414,[7, 2, 1, 3, 4, 0, 9]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨43207771750361735,[7, 10, 1, 5, 4, 12, 0, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t33151 : CornerProof.Search := .done
def c33164 : Cut := ⟨33164,[(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,-538180155470775)]⟩
def f33164 : AnnotatedLeaf := [⟨⟨6930318962352437,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1622774703855818,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19821208020280294,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43683292351439384,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t33164 : CornerProof.Search := .done
def c33175 : Cut := ⟨33175,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-4305441243766195,-3229080932824647),(0,679924198342819),(-1076360310941549,0)]⟩
def f33175 : AnnotatedLeaf := [⟨⟨28945722154204210,[0, 2, 7, 10, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨14655224580208481,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12480965871409853,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15975681432105391,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t33175 : CornerProof.Search := .done
def c33185 : Cut := ⟨33185,[(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-13313595982204130,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f33185 : AnnotatedLeaf := [⟨⟨21777322451192261,[7, 10, 3, 1, 4, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨2770412585379834,[0, 7, 10, 11, 4]⟩,.terminal⟩,⟨⟨26578276603444333,[0, 6, 7, 10, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20931582397911506,[0, 9, 7, 8, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t33185 : CornerProof.Search := .done
def c33189 : Cut := ⟨33189,[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-538180155470775,0)]⟩
def f33189 : AnnotatedLeaf := [⟨⟨24175880669617864,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5716818782553092,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12513250699957794,[0, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29651643885799184,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t33189 : CornerProof.Search := .done
def c33201 : Cut := ⟨33201,[(66026219018932111,67205258644270184),(337794852659358022,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f33201 : AnnotatedLeaf := [⟨⟨937943868809832,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨33624285656725041,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36106217391274357,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨1389147121118704,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33201 : CornerProof.Search := .done
def c33206 : Cut := ⟨33206,[(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f33206 : AnnotatedLeaf := [⟨⟨22811365859171125,[2, 7, 1, 5, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨21647099534901353,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8887769701345837,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18711358942509619,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t33206 : CornerProof.Search := .done
def c33211 : Cut := ⟨33211,[(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(12270828921603062,16318180760227669),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f33211 : AnnotatedLeaf := [⟨⟨29517406136541265,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18898038767556461,[0, 2, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨12235493318638743,[0, 2, 8, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11406655815191465,[0, 6, 2, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t33211 : CornerProof.Search := .done
def cuts : List Cut := [c33101,c33105,c33109,c33115,c33117,c33122,c33130,c33141,c33144,c33147,c33151,c33164,c33175,c33185,c33189,c33201,c33206,c33211]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33101,t33101,c33101.box),(f33105,t33105,c33105.box),(f33109,t33109,c33109.box),(f33115,t33115,c33115.box),(f33117,t33117,c33117.box),(f33122,t33122,c33122.box),(f33130,t33130,c33130.box),(f33141,t33141,c33141.box),(f33144,t33144,c33144.box),(f33147,t33147,c33147.box),(f33151,t33151,c33151.box),(f33164,t33164,c33164.box),(f33175,t33175,c33175.box),(f33185,t33185,c33185.box),(f33189,t33189,c33189.box),(f33201,t33201,c33201.box),(f33206,t33206,c33206.box),(f33211,t33211,c33211.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33101 : FifthStrict.CornerKernel.rawCheck f33101 t33101 c33101.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33101 : StrictCut c33101 := physical c33101 f33101 t33101 check33101
theorem check33105 : FifthStrict.CornerKernel.rawCheck f33105 t33105 c33105.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33105 : StrictCut c33105 := physical c33105 f33105 t33105 check33105
theorem check33109 : FifthStrict.CornerKernel.rawCheck f33109 t33109 c33109.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33109 : StrictCut c33109 := physical c33109 f33109 t33109 check33109
theorem check33115 : FifthStrict.CornerKernel.rawCheck f33115 t33115 c33115.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33115 : StrictCut c33115 := physical c33115 f33115 t33115 check33115
theorem check33117 : FifthStrict.CornerKernel.rawCheck f33117 t33117 c33117.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33117 : StrictCut c33117 := physical c33117 f33117 t33117 check33117
theorem check33122 : FifthStrict.CornerKernel.rawCheck f33122 t33122 c33122.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33122 : StrictCut c33122 := physical c33122 f33122 t33122 check33122
theorem check33130 : FifthStrict.CornerKernel.rawCheck f33130 t33130 c33130.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33130 : StrictCut c33130 := physical c33130 f33130 t33130 check33130
theorem check33141 : FifthStrict.CornerKernel.rawCheck f33141 t33141 c33141.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33141 : StrictCut c33141 := physical c33141 f33141 t33141 check33141
theorem check33144 : FifthStrict.CornerKernel.rawCheck f33144 t33144 c33144.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33144 : StrictCut c33144 := physical c33144 f33144 t33144 check33144
theorem check33147 : FifthStrict.CornerKernel.rawCheck f33147 t33147 c33147.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33147 : StrictCut c33147 := physical c33147 f33147 t33147 check33147
theorem check33151 : FifthStrict.CornerKernel.rawCheck f33151 t33151 c33151.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33151 : StrictCut c33151 := physical c33151 f33151 t33151 check33151
theorem check33164 : FifthStrict.CornerKernel.rawCheck f33164 t33164 c33164.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33164 : StrictCut c33164 := physical c33164 f33164 t33164 check33164
theorem check33175 : FifthStrict.CornerKernel.rawCheck f33175 t33175 c33175.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33175 : StrictCut c33175 := physical c33175 f33175 t33175 check33175
theorem check33185 : FifthStrict.CornerKernel.rawCheck f33185 t33185 c33185.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33185 : StrictCut c33185 := physical c33185 f33185 t33185 check33185
theorem check33189 : FifthStrict.CornerKernel.rawCheck f33189 t33189 c33189.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33189 : StrictCut c33189 := physical c33189 f33189 t33189 check33189
theorem check33201 : FifthStrict.CornerKernel.rawCheck f33201 t33201 c33201.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33201 : StrictCut c33201 := physical c33201 f33201 t33201 check33201
theorem check33206 : FifthStrict.CornerKernel.rawCheck f33206 t33206 c33206.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33206 : StrictCut c33206 := physical c33206 f33206 t33206 check33206
theorem check33211 : FifthStrict.CornerKernel.rawCheck f33211 t33211 c33211.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33211 : StrictCut c33211 := physical c33211 f33211 t33211 check33211
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33101
  · exact area33105
  · exact area33109
  · exact area33115
  · exact area33117
  · exact area33122
  · exact area33130
  · exact area33141
  · exact area33144
  · exact area33147
  · exact area33151
  · exact area33164
  · exact area33175
  · exact area33185
  · exact area33189
  · exact area33201
  · exact area33206
  · exact area33211
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0579
